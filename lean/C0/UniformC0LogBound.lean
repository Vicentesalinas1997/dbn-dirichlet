import C0.UniformC0Integral
import C0.GaussianLogMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Logarithmic estimate in the uniform `C₀` bound

This file develops the calculus estimates for the integral expression
`gIntegral` used in the bound for the leading Riemann--Siegel coefficient.
The conductor and branch assumptions are kept only where they are part of
the statement being proved.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.UniformC0LogBound

open MeasureTheory
open Filter
open scoped Topology
open DirichletHeat.C0.UniformC0Integral
open DirichletHeat.C0.GaussianLogMoment

private def gaussianPrefix (m : ℕ) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, gaussianDensity m x

private def gaussianTail (m : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioi a, gaussianDensity m x / x

private def gPrime (m : ℕ) (a : ℝ) : ℝ :=
  -gaussianPrefix m a / a ^ 2

private def gSecond (m : ℕ) (a : ℝ) : ℝ :=
  (2 * gaussianPrefix m a - a * gaussianDensity m a) / a ^ 3

private theorem gaussian_integrable (m : ℕ) (hm : 0 < m) :
    Integrable (gaussianDensity m) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcoef : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  change IntegrableOn (fun x : ℝ =>
    Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2))) (Set.Ioi 0)
  simpa [gaussianDensity, neg_mul] using
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hcoef)

private theorem gaussian_integrable_Ioi (m : ℕ) (hm : 0 < m) (a : ℝ) :
    Integrable (gaussianDensity m) (volume.restrict (Set.Ioi a)) := by
  have hcoef : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hwhole : Integrable (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2))) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq hcoef)
  have hgauss : Integrable (gaussianDensity m) := by
    exact hwhole.congr (Filter.Eventually.of_forall fun x => by
      simp [gaussianDensity])
  exact hgauss.integrableOn

private theorem gaussian_div_max_integrable (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => gaussianDensity m x / max x a)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hgauss := gaussian_integrable m hm
  have hbound : Integrable (fun x : ℝ => (1 / a) * gaussianDensity m x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hgauss.const_mul (1 / a)
  have hg : Measurable (gaussianDensity m) := by
    change Measurable (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
    fun_prop
  have hden : Measurable (fun x : ℝ => max x a) := measurable_id.max measurable_const
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => gaussianDensity m x / max x a)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact (hg.div hden).aestronglyMeasurable
  apply hbound.mono' hmeas
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hax : 0 < max x a := lt_of_lt_of_le ha (le_max_right x a)
  have hrecip : 1 / max x a ≤ 1 / a := one_div_le_one_div_of_le ha (le_max_right x a)
  have hgx : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
  have hnorm : ‖gaussianDensity m x / max x a‖ ≤ (1 / a) * gaussianDensity m x := by
    calc
      ‖gaussianDensity m x / max x a‖ =
          gaussianDensity m x * (1 / max x a) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hgx (le_of_lt hax))]
        simp [div_eq_mul_inv]
      _ ≤ gaussianDensity m x * (1 / a) :=
        mul_le_mul_of_nonneg_left hrecip hgx
      _ = (1 / a) * gaussianDensity m x := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hgx)] using hnorm

private theorem gaussian_div_self_integrable (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => gaussianDensity m x / x)
      (volume.restrict (Set.Ioi a)) := by
  have hrestrict := gaussian_integrable_Ioi m hm a
  have hbound : Integrable (fun x : ℝ => (1 / a) * gaussianDensity m x)
      (volume.restrict (Set.Ioi a)) := hrestrict.const_mul (1 / a)
  have hg : Measurable (gaussianDensity m) := by
    change Measurable (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
    fun_prop
  have hden : Measurable (fun x : ℝ => x) := measurable_id
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => gaussianDensity m x / x)
      (volume.restrict (Set.Ioi a)) := (hg.div hden).aestronglyMeasurable
  apply hbound.mono' hmeas
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx : a ≤ x := le_of_lt hx
  have hgx : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
  have hxpos : 0 < x := lt_of_lt_of_le ha hx
  have hrecip : 1 / x ≤ 1 / a := one_div_le_one_div_of_le ha hx
  have hnorm : ‖gaussianDensity m x / x‖ ≤ (1 / a) * gaussianDensity m x := by
    calc
      ‖gaussianDensity m x / x‖ = gaussianDensity m x * (1 / x) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hgx (le_of_lt hxpos))]
        simp [div_eq_mul_inv]
      _ ≤ gaussianDensity m x * (1 / a) :=
        mul_le_mul_of_nonneg_left hrecip hgx
      _ = (1 / a) * gaussianDensity m x := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hgx)] using hnorm

private theorem gIntegral_split (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    gIntegral m a =
      (∫ x in (0 : ℝ)..a, gaussianDensity m x) / a +
        ∫ x in Set.Ioi a, gaussianDensity m x / x := by
  let f : ℝ → ℝ := fun x => gaussianDensity m x / max x a
  have htotal : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    change Integrable (fun x : ℝ => gaussianDensity m x / max x a)
      (volume.restrict (Set.Ioi (0 : ℝ)))
    exact gaussian_div_max_integrable m hm a ha
  have htail : IntegrableOn f (Set.Ioi a) := by
    have hgauss := gaussian_integrable_Ioi m hm a
    have hbound : Integrable (fun x : ℝ => (1 / a) * gaussianDensity m x)
        (volume.restrict (Set.Ioi a)) := hgauss.const_mul (1 / a)
    have hg : Measurable (gaussianDensity m) := by
      change Measurable (fun x : ℝ =>
        Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
      fun_prop
    have hden : Measurable (fun x : ℝ => max x a) := measurable_id.max measurable_const
    have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) := by
      dsimp [f]
      exact (hg.div hden).aestronglyMeasurable
    apply hbound.mono' hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans ha hx
    have hxle : a ≤ x := le_of_lt hx
    have hrecip : 1 / max x a ≤ 1 / a :=
      one_div_le_one_div_of_le ha (le_max_right x a)
    have hgx : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
    have hnorm : ‖f x‖ ≤ (1 / a) * gaussianDensity m x := by
      dsimp [f]
      calc
        ‖gaussianDensity m x / max x a‖ =
            gaussianDensity m x * (1 / max x a) := by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (div_nonneg hgx (le_of_lt (lt_of_lt_of_le ha (le_max_right x a))))]
          simp [div_eq_mul_inv]
        _ ≤ gaussianDensity m x * (1 / a) :=
          mul_le_mul_of_nonneg_left hrecip hgx
        _ = (1 / a) * gaussianDensity m x := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hgx)] using hnorm
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (f := f) htotal htail
  have hprefix : (∫ x in (0 : ℝ)..a, f x) =
      (∫ x in (0 : ℝ)..a, gaussianDensity m x) / a := by
    have hcongr : (∫ x in (0 : ℝ)..a, f x) =
        ∫ x in (0 : ℝ)..a, gaussianDensity m x / a := by
      apply intervalIntegral.integral_congr_Ioo_of_le ha.le
      intro x hx
      simp [f, max_eq_right hx.2.le]
    rw [hcongr, intervalIntegral.integral_div]
  have htail' : (∫ x in Set.Ioi a, f x) =
      ∫ x in Set.Ioi a, gaussianDensity m x / x := by
    apply setIntegral_congr_ae measurableSet_Ioi
    exact Filter.Eventually.of_forall fun x hx => by
      simp [f, max_eq_left (le_of_lt (Set.mem_Ioi.mp hx))]
  change (∫ x in Set.Ioi (0 : ℝ), f x) = _
  rw [← hprefix, ← htail']
  exact hsplit.symm

private theorem gaussianTail_hasDerivAt (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt (gaussianTail m) (-(gaussianDensity m a / a)) a := by
  let f : ℝ → ℝ := fun x => gaussianDensity m x / x
  have hcontg : ContinuousAt (gaussianDensity m) a := by
    change ContinuousAt (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2))) a
    fun_prop
  have hcont : ContinuousAt f a := by
    dsimp [f]
    exact hcontg.div continuousAt_id (ne_of_gt ha)
  have hfmeas : Measurable f := by
    dsimp [f, gaussianDensity]
    fun_prop
  have hinterval : IntervalIntegrable f volume a a := by simp [f]
  have hInt : HasDerivAt (fun x => ∫ y in a..x, f y) (f a) a := by
    exact (intervalIntegral.integral_hasStrictDerivAt_right hinterval
      hfmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).hasDerivAt
  have heq : gaussianTail m =ᶠ[𝓝 a]
      fun x => gaussianTail m a - ∫ y in a..x, f y := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi'
      (gaussian_div_self_integrable m hm a ha)
      (gaussian_div_self_integrable m hm x hxpos)
    have hsub' : gaussianTail m a - gaussianTail m x = ∫ y in a..x, f y := by
      simpa [gaussianTail, f] using hsub
    change gaussianTail m x = gaussianTail m a - ∫ y in a..x, f y
    linarith
  have hresult : HasDerivAt
      (fun x => gaussianTail m a - ∫ y in a..x, f y) (-f a) a := by
    convert (hasDerivAt_const a (gaussianTail m a)).sub hInt using 1 <;> simp
  convert hresult.congr_of_eventuallyEq heq using 1

private theorem gaussianPrefix_hasDerivAt (m : ℕ) (a : ℝ) :
    HasDerivAt (gaussianPrefix m) (gaussianDensity m a) a := by
  have hg : Continuous (gaussianDensity m) := by
    change Continuous (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
    fun_prop
  change HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, gaussianDensity m x)
    (gaussianDensity m a) a
  exact (hg.integral_hasStrictDerivAt 0 a).hasDerivAt

private theorem gIntegral_hasDerivAt (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt (gIntegral m) (gPrime m a) a := by
  have hpre := gaussianPrefix_hasDerivAt m a
  have hquot := hpre.div (hasDerivAt_id a) (ne_of_gt ha)
  have htail := gaussianTail_hasDerivAt m hm a ha
  have hsum : HasDerivAt
      (fun x => gaussianPrefix m x / x + gaussianTail m x)
      (gaussianDensity m a / a - gaussianPrefix m a / a ^ 2 -
        gaussianDensity m a / a) a := by
    have hsum0 := hquot.add htail
    have hfun : gaussianPrefix m / id + gaussianTail m =
        (fun x => gaussianPrefix m x / x + gaussianTail m x) := by
      funext x
      rfl
    rw [hfun] at hsum0
    apply hsum0.congr_deriv
    simp only [id_eq, one_mul]
    field_simp [ne_of_gt ha]
    <;> ring
  have heq : gIntegral m =ᶠ[𝓝 a]
      fun x => gaussianPrefix m x / x + gaussianTail m x := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact gIntegral_split m hm x hx
  have h := hsum.congr_of_eventuallyEq heq
  apply h.congr_deriv
  simp [gPrime]
  ring

private theorem gaussianPrefix_lower_bound (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    a * gaussianDensity m a ≤ gaussianPrefix m a := by
  have hg : Continuous (gaussianDensity m) := by
    change Continuous (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
    fun_prop
  have hconst : IntervalIntegrable (fun _ : ℝ => gaussianDensity m a) volume 0 a := by
    simp
  have hgauss : IntervalIntegrable (gaussianDensity m) volume 0 a :=
    hg.intervalIntegrable _ _
  have hcoef : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hmono := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := a) (f := fun _ : ℝ => gaussianDensity m a)
    (g := gaussianDensity m) ha.le hconst hgauss
    (fun x hx => by
      have hx0 : 0 ≤ x := hx.1
      have hxa : x ≤ a := hx.2
      have hxsq : x ^ 2 ≤ a ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hxsq hcoef.le
      apply Real.exp_le_exp.mpr
      linarith)
  have hconstInt : (∫ x in (0 : ℝ)..a, (fun _ : ℝ => gaussianDensity m a) x) =
      a * gaussianDensity m a := by simp
  rw [hconstInt] at hmono
  exact hmono

private theorem gPrime_hasDerivAt (m : ℕ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (gPrime m) (gSecond m a) a := by
  have hpre := gaussianPrefix_hasDerivAt m a
  have hnum : HasDerivAt (fun x => -gaussianPrefix m x)
      (-gaussianDensity m a) a := hpre.neg
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    change HasDerivAt (id ^ 2) (2 * a) a
    simpa using (hasDerivAt_id a).pow 2
  have hquot := hnum.div hden (pow_ne_zero 2 (ne_of_gt ha))
  change HasDerivAt (fun x => -gaussianPrefix m x / x ^ 2) _ _ at hquot
  have hquot' : HasDerivAt (gPrime m) (gSecond m a) a := by
    apply hquot.congr_deriv
    change ((-gaussianDensity m a * a ^ 2 -
      -gaussianPrefix m a * (2 * a)) / (a ^ 2) ^ 2) =
      (2 * gaussianPrefix m a - a * gaussianDensity m a) / a ^ 3
    field_simp [ne_of_gt ha]
    ring
  exact hquot'

private theorem gSecond_nonneg (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) : 0 ≤ gSecond m a := by
  have hprefix := gaussianPrefix_lower_bound m hm a ha
  have hgauss : 0 ≤ gaussianDensity m a := (Real.exp_pos _).le
  have hnum : 0 ≤ 2 * gaussianPrefix m a - a * gaussianDensity m a := by
    nlinarith
  exact div_nonneg hnum (le_of_lt (pow_pos ha 3))

/-- The integral profile is convex on the positive half-line.  This is
proved from its first and second derivatives, rather than assumed in the
midpoint-sum estimate. -/
theorem gIntegral_convexOn (m : ℕ) (hm : 0 < m) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (gIntegral m) := by
  have hD : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  have hderiv : ∀ a ∈ Set.Ioi (0 : ℝ),
      deriv (gIntegral m) a = gPrime m a := by
    intro a ha
    exact (gIntegral_hasDerivAt m hm a ha).deriv
  have hf' : DifferentiableOn ℝ (gIntegral m) (Set.Ioi (0 : ℝ)) := by
    intro a ha
    exact (gIntegral_hasDerivAt m hm a ha).differentiableAt.differentiableWithinAt
  have hg' : DifferentiableOn ℝ (deriv (gIntegral m)) (Set.Ioi (0 : ℝ)) := by
    intro a ha
    have hlocal : deriv (gIntegral m) =ᶠ[𝓝 a] gPrime m := by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      exact hderiv x hx
    exact (gPrime_hasDerivAt m a ha).congr_of_eventuallyEq hlocal
      |>.differentiableAt.differentiableWithinAt
  have hsecond : ∀ a ∈ Set.Ioi (0 : ℝ),
      0 ≤ (deriv^[2] (gIntegral m)) a := by
    intro a ha
    have hlocal : deriv (gIntegral m) =ᶠ[𝓝 a] gPrime m := by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      exact hderiv x hx
    have hderiv2 : HasDerivAt (deriv (gIntegral m)) (gSecond m a) a :=
      (gPrime_hasDerivAt m a ha).congr_of_eventuallyEq hlocal
    have hiter : (deriv^[2] (gIntegral m)) a = gSecond m a := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact hderiv2.deriv
    rw [hiter]
    exact gSecond_nonneg m hm a ha
  exact convexOn_of_deriv2_nonneg' hD hf' hg' hsecond

private theorem gIntegral_nonneg (m : ℕ)
    (a : ℝ) (ha : 0 < a) : 0 ≤ gIntegral m a := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hden : 0 < max x a := lt_of_lt_of_le ha (le_max_right x a)
  exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hden)

private theorem gaussianPrefix_le_length (m : ℕ) (a : ℝ)
    (ha : 0 ≤ a) : gaussianPrefix m a ≤ a := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 a := by simp
  have hgauss : IntervalIntegrable (gaussianDensity m) volume 0 a := by
    have hcont : Continuous (gaussianDensity m) := by
      change Continuous (fun x : ℝ =>
        Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
      fun_prop
    exact hcont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := a) (f := gaussianDensity m)
    (g := fun _ : ℝ => (1 : ℝ)) ha hgauss hconst
    (fun x _ => Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
      mul_nonneg (by positivity) (sq_nonneg x))
  have hlength : (∫ x in (0 : ℝ)..a, (fun _ : ℝ => (1 : ℝ)) x) = a := by simp
  simpa [gaussianPrefix, hlength] using hmono

private theorem gaussianTail_split_at_one (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    gaussianTail m a = (∫ x in a..1, gaussianDensity m x / x) +
      gaussianTail m 1 := by
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi'
    (gaussian_div_self_integrable m hm a ha)
    (gaussian_div_self_integrable m hm 1 one_pos)
  have hsub' : gaussianTail m a - gaussianTail m 1 =
      ∫ x in a..1, gaussianDensity m x / x := by
    simpa [gaussianTail] using hsub
  linarith

private theorem gaussianTail_one_le (m : ℕ) (hm : 0 < m) :
    gaussianTail m 1 ≤ ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x := by
  have hf := gaussian_div_self_integrable m hm 1 one_pos
  have hg := gaussian_integrable_Ioi m hm 1
  apply setIntegral_mono_on hf hg measurableSet_Ioi
  intro x hx
  have hx' : 1 ≤ x := le_of_lt hx
  have hgx : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
  calc
    gaussianDensity m x / x = gaussianDensity m x * (1 / x) := by ring
    _ ≤ gaussianDensity m x * 1 :=
      mul_le_mul_of_nonneg_left
        (by simpa using one_div_le_one_div_of_le one_pos hx') hgx
    _ = gaussianDensity m x := by ring

private theorem gaussian_recip_interval_bound (m : ℕ) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ x in a..1, gaussianDensity m x / x) ≤ 2 / Real.sqrt a := by
  have hgauss : ContinuousOn (gaussianDensity m) (Set.Icc a 1) := by
    have hcont : Continuous (gaussianDensity m) := by
      change Continuous (fun x : ℝ =>
        Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
      fun_prop
    exact hcont.continuousOn
  have hdiv : ContinuousOn (fun x : ℝ => gaussianDensity m x / x)
      (Set.Icc a 1) := by
    apply hgauss.div continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hf : IntervalIntegrable (fun x : ℝ => gaussianDensity m x / x)
      volume a 1 := hdiv.intervalIntegrable_of_Icc ha1
  have hpcont : ContinuousOn (fun x : ℝ => x ^ (-1 / 2 : ℝ))
      (Set.Icc a 1) := by
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ))
      volume a 1 := hpcont.intervalIntegrable_of_Icc ha1
  have hpScaled : IntervalIntegrable
      (fun x : ℝ => (1 / Real.sqrt a) * x ^ (-1 / 2 : ℝ)) volume a 1 :=
    hp.const_mul (1 / Real.sqrt a)
  have hpoint : ∀ x ∈ Set.Icc a 1,
      gaussianDensity m x / x ≤ (1 / Real.sqrt a) * x ^ (-1 / 2 : ℝ) := by
    intro x hx
    have hax : a ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hxpos : 0 < x := lt_of_lt_of_le ha hax
    have hsqrt : Real.sqrt a ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
    have hrecip : 1 / Real.sqrt x ≤ 1 / Real.sqrt a :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha) hsqrt
    have hdensity : gaussianDensity m x ≤ 1 := by
      change Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)) ≤ 1
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (by positivity) (sq_nonneg x)))
    have hsplit : 1 / x = (1 / Real.sqrt x) * (1 / Real.sqrt x) := by
      have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
      field_simp [ne_of_gt hxpos, ne_of_gt (Real.sqrt_pos.mpr hxpos)]
      nlinarith [hs]
    calc
      gaussianDensity m x / x ≤ 1 / x :=
        div_le_div_of_nonneg_right hdensity (le_of_lt hxpos)
      _ = (1 / Real.sqrt x) * (1 / Real.sqrt x) := hsplit
      _ ≤ (1 / Real.sqrt a) * (1 / Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hrecip (by positivity)
      _ = (1 / Real.sqrt a) * x ^ (-1 / 2 : ℝ) := by
        congr 1
        rw [one_div, Real.sqrt_eq_rpow]
        have hrpow : x ^ (-1 / 2 : ℝ) = (x ^ (1 / 2 : ℝ))⁻¹ := by
          convert Real.rpow_neg hxpos.le (1 / 2 : ℝ) using 1 <;> norm_num
        rw [hrpow]
  have hmono := intervalIntegral.integral_mono_on ha1 hf hpScaled hpoint
  have hpow : (∫ x in a..1, x ^ (-1 / 2 : ℝ)) ≤ 2 := by
    have hp01 : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ))
        volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)]
        (fun x : ℝ => x ^ (-1 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.rpow_nonneg hx.1.le _
    have hsub := intervalIntegral.integral_mono_interval
      (c := (0 : ℝ)) (d := 1) (by linarith) ha1 le_rfl hnonneg hp01
    have hval : (∫ x in (0 : ℝ)..1, x ^ (-1 / 2 : ℝ)) = 2 := by
      rw [integral_rpow (a := (0 : ℝ)) (b := 1) (r := (-1 / 2 : ℝ))
        (Or.inl (by norm_num))]
      norm_num
    rw [hval] at hsub
    exact hsub
  calc
    (∫ x in a..1, gaussianDensity m x / x) ≤
        ∫ x in a..1, (1 / Real.sqrt a) * x ^ (-1 / 2 : ℝ) := hmono
    _ = (1 / Real.sqrt a) * ∫ x in a..1, x ^ (-1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (1 / Real.sqrt a) * 2 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 / Real.sqrt a := by ring

private theorem gaussianTail_bound (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    gaussianTail m a ≤ 2 / Real.sqrt a +
      ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x := by
  by_cases ha1 : a ≤ 1
  · rw [gaussianTail_split_at_one m hm a ha]
    have hfirst := gaussian_recip_interval_bound m a ha ha1
    have htail := gaussianTail_one_le m hm
    linarith
  · have h1a : 1 ≤ a := le_of_not_ge ha1
    have hfa := gaussian_div_self_integrable m hm a ha
    have hga := gaussian_integrable_Ioi m hm a
    have hmono₁ : gaussianTail m a ≤
        ∫ x in Set.Ioi a, gaussianDensity m x := by
      apply setIntegral_mono_on hfa hga measurableSet_Ioi
      intro x hx
      have hx1 : 1 ≤ x := le_trans h1a (le_of_lt hx)
      have hgx : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
      calc
        gaussianDensity m x / x = gaussianDensity m x * (1 / x) := by ring
        _ ≤ gaussianDensity m x * 1 :=
          mul_le_mul_of_nonneg_left
            (by simpa using one_div_le_one_div_of_le one_pos hx1) hgx
        _ = gaussianDensity m x := by ring
    have hset : Set.Ioi a ⊆ Set.Ioi (1 : ℝ) := by
      intro x hx
      exact lt_of_le_of_lt h1a hx
    have hmono₂ : (∫ x in Set.Ioi a, gaussianDensity m x) ≤
        ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x := by
      apply setIntegral_mono_set (gaussian_integrable_Ioi m hm 1)
        (ae_of_all _ (fun x => (Real.exp_pos _).le))
      exact ae_of_all _ hset
    have hsmall : 0 ≤ 2 / Real.sqrt a := by positivity
    linarith

private theorem gIntegral_upper_bound (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) :
    gIntegral m a ≤ 1 + 2 / Real.sqrt a +
      ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x := by
  rw [gIntegral_split m hm a ha]
  have hpref := gaussianPrefix_le_length m a ha.le
  have hpref' : gaussianPrefix m a / a ≤ 1 := by
    calc
      gaussianPrefix m a / a ≤ a / a :=
        div_le_div_of_nonneg_right hpref ha.le
      _ = 1 := div_self (ne_of_gt ha)
  have htail := gaussianTail_bound m hm a ha
  calc
    gaussianPrefix m a / a + gaussianTail m a ≤ 1 + gaussianTail m a :=
      by simpa [add_comm] using add_le_add_right hpref' (gaussianTail m a)
    _ ≤ 1 + (2 / Real.sqrt a + ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x) :=
      by simpa [add_comm] using add_le_add_left htail 1
    _ = 1 + 2 / Real.sqrt a + ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x := by ring

/-- The singularity of `gIntegral` at zero is integrable.  The proof gives an
explicit power majorant, derived from the integral split; no integrability
assumption is added. -/
theorem gIntegral_integrableOn (m : ℕ) (hm : 0 < m) :
    IntegrableOn (gIntegral m) (Set.Ioo (0 : ℝ) (m : ℝ)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpow : IntegrableOn (fun a : ℝ => a ^ (-1 / 2 : ℝ))
      (Set.Ioo (0 : ℝ) (m : ℝ)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hmR).2 (by norm_num)
  let C : ℝ := ∫ x in Set.Ioi (1 : ℝ), gaussianDensity m x
  have hCint : IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) (m : ℝ)) := by
    exact integrableOn_const (ne_of_lt
      (measure_Ioo_lt_top (a := (0 : ℝ)) (b := (m : ℝ))))
  have hmajor : IntegrableOn
      (fun a : ℝ => (1 + C) + 2 * a ^ (-1 / 2 : ℝ))
      (Set.Ioo (0 : ℝ) (m : ℝ)) := by
    have hconst : IntegrableOn (fun _ : ℝ => 1 + C)
        (Set.Ioo (0 : ℝ) (m : ℝ)) :=
      integrableOn_const (ne_of_lt
        (measure_Ioo_lt_top (a := (0 : ℝ)) (b := (m : ℝ))))
    have hpow' := hpow.const_mul 2
    have heq : (fun a : ℝ => (1 + C) + 2 * a ^ (-1 / 2 : ℝ)) =
        (fun a => (1 + C) + 2 * a ^ (-1 / 2 : ℝ)) := rfl
    rw [heq]
    exact hconst.add hpow'
  have hcont : ContinuousOn (gIntegral m) (Set.Ioo (0 : ℝ) (m : ℝ)) := by
    intro a ha
    exact (gIntegral_hasDerivAt m hm a ha.1).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (gIntegral m)
      (volume.restrict (Set.Ioo (0 : ℝ) (m : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  apply hmajor.mono' hmeas
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with a ha
  have ha' : 0 < a := ha.1
  have hnonneg := gIntegral_nonneg m a ha'
  have hup := gIntegral_upper_bound m hm a ha'
  have hrpow : a ^ (-1 / 2 : ℝ) = (Real.sqrt a)⁻¹ := by
    have h := Real.rpow_neg (le_of_lt ha') (1 / 2 : ℝ)
    have hexp : -(1 / 2 : ℝ) = -1 / 2 := by ring
    rw [← hexp, Real.sqrt_eq_rpow]
    exact h
  have hbound : ‖gIntegral m a‖ ≤ (1 + C) + 2 * a ^ (-1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      gIntegral m a ≤ 1 + 2 / Real.sqrt a + C := by simpa [C] using hup
      _ = (1 + C) + 2 * a ^ (-1 / 2 : ℝ) := by rw [hrpow]; ring
  exact hbound

/-- On one unit cell, the midpoint value of a convex `gIntegral` is at most
the integral over that cell. The proof pairs points by reflection about the
midpoint; the endpoint at zero is discarded only as a null set. -/
private theorem gIntegral_midpoint_cell (m j : ℕ) (hm : 0 < m) (hjm : j < m) :
    gIntegral m ((j : ℝ) + 1 / 2) ≤
      ∫ x in (j : ℝ)..((j : ℝ) + 1), gIntegral m x := by
  let a : ℝ := (j : ℝ)
  have ha0 : 0 ≤ a := by simp [a]
  have hab : a ≤ a + 1 := by linarith
  have habm : a + 1 ≤ (m : ℝ) := by
    dsimp [a]
    exact_mod_cast (Nat.succ_le_of_lt hjm)
  have hglobal := gIntegral_integrableOn m hm
  have hcell : IntegrableOn (gIntegral m) (Set.Ioo a (a + 1)) :=
    hglobal.mono_set (by
      intro x hx
      constructor
      · exact lt_of_le_of_lt ha0 hx.1
      · exact lt_of_lt_of_le hx.2 habm)
  have hInt : IntervalIntegrable (gIntegral m) volume a (a + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hcell
  have hMirror : IntervalIntegrable
      (fun x : ℝ => gIntegral m (2 * a + 1 - x)) volume a (a + 1) := by
    have hs := hInt.symm.comp_sub_left (2 * a + 1)
    have hleft : 2 * a + 1 - (a + 1) = a := by ring
    have hright : 2 * a + 1 - a = a + 1 := by ring
    rw [hleft, hright] at hs
    exact hs
  have hsum : IntervalIntegrable
      (fun x : ℝ => (1 / 2 : ℝ) * gIntegral m x +
        (1 / 2 : ℝ) * gIntegral m (2 * a + 1 - x)) volume a (a + 1) := by
    exact (hInt.const_mul (1 / 2)).add (hMirror.const_mul (1 / 2))
  have hconv := gIntegral_convexOn m hm
  have hpoint : ∀ x ∈ Set.Ioc a (a + 1), x ≠ a + 1 →
      gIntegral m (a + 1 / 2) ≤
        (1 / 2 : ℝ) * gIntegral m x +
          (1 / 2 : ℝ) * gIntegral m (2 * a + 1 - x) := by
    intro x hx hxne
    have hxlt : x < a + 1 := lt_of_le_of_ne hx.2 hxne
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hypos : 0 < 2 * a + 1 - x := by linarith
    have hxmem : x ∈ Set.Ioi (0 : ℝ) := hxpos
    have hymem : 2 * a + 1 - x ∈ Set.Ioi (0 : ℝ) := hypos
    have hJ := hconv.2 hxmem hymem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 * a + 1 - x) = a + 1 / 2 := by
      dsimp [smul_eq_mul]
      ring
    rw [hmid] at hJ
    convert hJ using 1 <;> ring
  have hpointAE :
      (fun _ : ℝ => gIntegral m (a + 1 / 2)) ≤ᵐ[volume.restrict (Set.Icc a (a + 1))]
        (fun x => (1 / 2 : ℝ) * gIntegral m x +
          (1 / 2 : ℝ) * gIntegral m (2 * a + 1 - x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne a),
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (a + 1))]
      with x hx hxa hxb
    have hxlo : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
    exact hpoint x ⟨hxlo, hx.2⟩ hxb
  have hleft : (∫ x in a..a + 1, gIntegral m (a + 1 / 2)) =
      gIntegral m (a + 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp [ha0]
  have hConstInt : IntervalIntegrable
      (fun _ : ℝ => gIntegral m (a + 1 / 2)) volume a (a + 1) := by
    simp
  have hmirrorInt : (∫ x in a..a + 1, gIntegral m (2 * a + 1 - x)) =
      ∫ x in a..a + 1, gIntegral m x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hright :
      (∫ x in a..a + 1,
        (1 / 2 : ℝ) * gIntegral m x +
          (1 / 2 : ℝ) * gIntegral m (2 * a + 1 - x)) =
      ∫ x in a..a + 1, gIntegral m x := by
    rw [intervalIntegral.integral_add (hInt.const_mul (1 / 2))
      (hMirror.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hmirrorInt]
    ring
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hConstInt hsum hpointAE
  have hmono' : gIntegral m (a + 1 / 2) ≤
      ∫ x in a..a + 1, gIntegral m x := by
    rw [hleft, hright] at hmono
    exact hmono
  simpa [a] using hmono'

/-- Summing the midpoint estimate over all unit cells. -/
theorem gIntegral_midpoint_sum (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) ≤
      ∫ x in (0 : ℝ)..(m : ℝ), gIntegral m x := by
  have hcellwise :
      ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) ≤
        ∑ j ∈ Finset.range m,
          ∫ x in (j : ℝ)..((j : ℝ) + 1), gIntegral m x := by
    apply Finset.sum_le_sum
    intro j hj
    exact gIntegral_midpoint_cell m j hm (Finset.mem_range.mp hj)
  have hint : ∀ k < m,
      IntervalIntegrable (gIntegral m) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hkm
    let a : ℝ := (k : ℝ)
    have ha0 : 0 ≤ a := by simp [a]
    have habm : a + 1 ≤ (m : ℝ) := by
      dsimp [a]
      exact_mod_cast (Nat.succ_le_of_lt hkm)
    have hglobal := gIntegral_integrableOn m hm
    have hcell : IntegrableOn (gIntegral m) (Set.Ioo a (a + 1)) :=
      hglobal.mono_set (by
        intro x hx
        constructor
        · exact lt_of_le_of_lt ha0 hx.1
        · exact lt_of_lt_of_le hx.2 habm)
    have hab : a ≤ a + 1 := by linarith
    have hcast : ((k + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
    rw [hcast, intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    simpa [a] using hcell
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := gIntegral m) (a := fun k : ℕ => (k : ℝ)) (n := m) hint
  calc
    ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) ≤
        ∑ j ∈ Finset.range m,
          ∫ x in (j : ℝ)..((j : ℝ) + 1), gIntegral m x := hcellwise
    _ = ∫ x in (0 : ℝ)..(m : ℝ), gIntegral m x := by
      simpa using hsum

private theorem inner_kernel_integral (u m : ℝ) (hu : 0 < u) (hm : 0 < m) :
    (∫ a in Set.Ioc (0 : ℝ) m, 1 / max u a) =
      if u < m then 1 + Real.log (m / u) else m / u := by
  have hcont : Continuous (fun a : ℝ => 1 / max u a) := by
    apply Continuous.div continuous_const
    · exact continuous_const.max continuous_id
    · intro a
      exact ne_of_gt (lt_of_lt_of_le hu (le_max_left u a))
  have hInt (a b : ℝ) : IntervalIntegrable (fun x : ℝ => 1 / max u x) volume a b :=
    hcont.intervalIntegrable a b
  have hset : (∫ a in Set.Ioc (0 : ℝ) m, 1 / max u a) =
      ∫ a in (0 : ℝ)..m, 1 / max u a := by
    rw [intervalIntegral.integral_of_le hm.le]
  rw [hset]
  split_ifs with hum
  · have hleftEq : Set.EqOn (fun a : ℝ => 1 / max u a) (fun _ => 1 / u)
        (Set.uIcc 0 u) := by
      intro a ha
      have hbounds : 0 ≤ a ∧ a ≤ u := by
        simpa [Set.uIcc, min_eq_left hu.le, max_eq_right hu.le] using ha
      change 1 / max u a = 1 / u
      rw [max_eq_left hbounds.2]
    have hleft : (∫ a in (0 : ℝ)..u, 1 / max u a) = 1 := by
      rw [intervalIntegral.integral_congr hleftEq, intervalIntegral.integral_const]
      simp [smul_eq_mul, hu.ne']
    have hrightEq : Set.EqOn (fun a : ℝ => 1 / max u a) (fun a => 1 / a)
        (Set.uIcc u m) := by
      intro a ha
      have hbounds : u ≤ a ∧ a ≤ m := by
        simpa [Set.uIcc, min_eq_left hum.le, max_eq_right hum.le] using ha
      change 1 / max u a = 1 / a
      rw [max_eq_right hbounds.1]
    have hright : (∫ a in u..m, 1 / max u a) = Real.log (m / u) := by
      rw [intervalIntegral.integral_congr hrightEq]
      simpa [one_div] using (integral_inv_of_pos hu hm)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt 0 u) (hInt u m)
    rw [hleft, hright] at hadd
    linarith
  · have hmu : m ≤ u := le_of_not_gt hum
    have hEq : Set.EqOn (fun a : ℝ => 1 / max u a) (fun _ => 1 / u)
        (Set.uIcc 0 m) := by
      intro a ha
      have hbounds : 0 ≤ a ∧ a ≤ m := by
        simpa [Set.uIcc, min_eq_left hm.le, max_eq_right hm.le] using ha
      change 1 / max u a = 1 / u
      rw [max_eq_left (le_trans hbounds.2 hmu)]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const]
    simp [smul_eq_mul, sub_zero, div_eq_mul_inv]


/-- Fubini swaps the two positive integrals defining the integral of
`gIntegral`.  Integrability on the product is derived from the already proved
integrability of `gIntegral`; no Fubini or integrability premise is postulated. -/
private theorem gIntegral_interval_swap (m : ℕ) (hm : 0 < m) :
    (∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a) =
      ∫ u in Set.Ioi (0 : ℝ),
        ∫ a in Set.Ioc (0 : ℝ) (m : ℝ),
          gaussianDensity m u / max u a := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (m : ℝ))
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℝ × ℝ → ℝ := fun p => gaussianDensity m p.2 / max p.2 p.1
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfmeas : Measurable f := by
    dsimp [f, gaussianDensity]
    fun_prop
  have hslice : ∀ᵐ a ∂μ, Integrable (fun u : ℝ => f (a, u)) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha0 : 0 < a := (Set.mem_Ioc.mp ha).1
    simpa [f, ν] using gaussian_div_max_integrable m hm a ha0
  have hgIoc : Integrable (gIntegral m) μ := by
    change IntegrableOn (gIntegral m) (Set.Ioc (0 : ℝ) (m : ℝ)) volume
    exact (gIntegral_integrableOn m hm).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hnormEq : (fun a : ℝ => ∫ u : ℝ, ‖f (a, u)‖ ∂ν) =ᵐ[μ] gIntegral m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha0 : 0 < a := (Set.mem_Ioc.mp ha).1
    have hinner : (∫ u : ℝ, ‖f (a, u)‖ ∂ν) =
        ∫ u in Set.Ioi (0 : ℝ), gaussianDensity m u / max u a := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hden : 0 < max u a := lt_of_lt_of_le hu0 (le_max_left u a)
      have hnum : 0 ≤ gaussianDensity m u := (Real.exp_pos _).le
      have hval : 0 ≤ gaussianDensity m u / max u a := div_nonneg hnum hden.le
      change ‖gaussianDensity m u / max u a‖ = _
      rw [Real.norm_of_nonneg hval]
    simpa [gIntegral] using hinner
  have hnormInt : Integrable (fun a : ℝ => ∫ u : ℝ, ‖f (a, u)‖ ∂ν) μ :=
    hgIoc.congr hnormEq.symm
  have hfprod : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hfmeas.aestronglyMeasurable).2 ⟨hslice, hnormInt⟩
  have hleft : (∫ a : ℝ, ∫ u : ℝ, f (a, u) ∂ν ∂μ) =
      ∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a := by
    have hinner : (fun a : ℝ => ∫ u : ℝ, f (a, u) ∂ν) =ᵐ[μ] gIntegral m := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      simpa [f, ν, gIntegral]
    calc
      _ = ∫ a : ℝ, gIntegral m a ∂μ := integral_congr_ae hinner
      _ = ∫ a in Set.Ioc (0 : ℝ) (m : ℝ), gIntegral m a := rfl
      _ = ∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a := by
        rw [intervalIntegral.integral_of_le hmR.le]
  have hswap : (∫ a : ℝ, ∫ u : ℝ, f (a, u) ∂ν ∂μ) =
      ∫ u : ℝ, ∫ a : ℝ, f (a, u) ∂μ ∂ν := by
    calc
      _ = ∫ p : ℝ × ℝ, f p ∂(μ.prod ν) := (integral_prod f hfprod).symm
      _ = ∫ u : ℝ, ∫ a : ℝ, f (a, u) ∂μ ∂ν := integral_prod_symm f hfprod
  rw [hleft] at hswap
  simpa [f, ν, μ] using hswap

/-- The swapped inner integral is evaluated exactly by splitting at `u=m`. -/
private theorem gIntegral_interval_swap_kernel (m : ℕ) (hm : 0 < m) :
    (∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a) =
      ∫ u in Set.Ioi (0 : ℝ), gaussianDensity m u *
        (if u < (m : ℝ) then 1 + Real.log ((m : ℝ) / u) else (m : ℝ) / u) := by
  rw [gIntegral_interval_swap m hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu : 0 < u := Set.mem_Ioi.mp hu
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hinner :
      (∫ a in Set.Ioc (0 : ℝ) (m : ℝ),
        gaussianDensity m u / max u a) = gaussianDensity m u *
          (if u < (m : ℝ) then 1 + Real.log ((m : ℝ) / u) else (m : ℝ) / u) := by
    calc
      _ = ∫ a in Set.Ioc (0 : ℝ) (m : ℝ),
          gaussianDensity m u * (1 / max u a) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro a ha
        ring
      _ = gaussianDensity m u *
          (∫ a in Set.Ioc (0 : ℝ) (m : ℝ), 1 / max u a) := by
        rw [integral_const_mul]
      _ = _ := by rw [inner_kernel_integral u (m : ℝ) hu hmR]
  simpa using hinner

private theorem integrable_gaussian_first_moment (alpha : ℝ) (halpha : 0 < alpha) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-alpha * x ^ 2)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x => Real.exp (-alpha * x ^ 2)
  let f' : ℝ → ℝ := fun x => (-2 * alpha) * (x * Real.exp (-alpha * x ^ 2))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have hp := (hasDerivAt_id x).pow 2
      convert hp using 1
      · funext y
        simp [id_eq]
      · norm_num [id_eq]
    have harg : HasDerivAt (fun y : ℝ => -alpha * y ^ 2) (-alpha * (2 * x)) x :=
      hpow.const_mul (-alpha)
    have h := (Real.hasDerivAt_exp (-alpha * x ^ 2)).comp x harg
    convert h using 1 <;> simp [f, f', Function.comp_def] <;> ring_nf
  have hderivNeg : ∀ x ∈ Set.Ioi (0 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := hx
    have hcoef : -2 * alpha ≤ 0 := by nlinarith
    have hposx : 0 ≤ x * Real.exp (-alpha * x ^ 2) := by positivity
    dsimp [f']
    exact mul_nonpos_of_nonpos_of_nonneg hcoef hposx
  have hpowsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hscaled : Tendsto (fun x : ℝ => alpha * x ^ 2) atTop atTop :=
    hpowsq.const_mul_atTop halpha
  have hneg : Tendsto (fun x : ℝ => -(alpha * x ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hscaled
  have hneg' : Tendsto (fun x : ℝ => -alpha * x ^ 2) atTop atBot := by
    refine hneg.congr' ?_
    filter_upwards with x
    ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    exact (Real.tendsto_exp_atBot.comp hneg').congr'
      (Filter.Eventually.of_forall fun _ => rfl)
  have hderivInt : IntegrableOn f' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos' hderiv hderivNeg hlim
  have hc : (-2 * alpha) ≠ 0 := by positivity
  have hscaledInt := hderivInt.const_mul ((-2 * alpha)⁻¹)
  have heq : (fun x : ℝ => (-2 * alpha)⁻¹ * f' x) =
      (fun x => x * Real.exp (-alpha * x ^ 2)) := by
    funext x
    dsimp [f']
    field_simp
  exact hscaledInt.congr (Filter.Eventually.of_forall fun x => congrFun heq x)

private theorem integral_gaussian_first_moment_tail (alpha a : ℝ)
    (ha : 0 < a) (halpha : 0 < alpha) :
    (∫ x in Set.Ioi a, x * Real.exp (-alpha * x ^ 2)) =
      Real.exp (-alpha * a ^ 2) / (2 * alpha) := by
  let f : ℝ → ℝ := fun x => Real.exp (-alpha * x ^ 2)
  let f' : ℝ → ℝ := fun x => (-2 * alpha) * (x * Real.exp (-alpha * x ^ 2))
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have hp := (hasDerivAt_id x).pow 2
      convert hp using 1
      · funext y
        simp [id_eq]
      · norm_num [id_eq]
    have harg : HasDerivAt (fun y : ℝ => -alpha * y ^ 2) (-alpha * (2 * x)) x :=
      hpow.const_mul (-alpha)
    have h := (Real.hasDerivAt_exp (-alpha * x ^ 2)).comp x harg
    convert h using 1 <;> simp [f, f', Function.comp_def] <;> ring_nf
  have hderivNeg : ∀ x ∈ Set.Ioi a, f' x ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := lt_trans ha hx
    have hcoef : -2 * alpha ≤ 0 := by nlinarith
    have hposx : 0 ≤ x * Real.exp (-alpha * x ^ 2) := by positivity
    dsimp [f']
    exact mul_nonpos_of_nonpos_of_nonneg hcoef hposx
  have hpowsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hscaled : Tendsto (fun x : ℝ => alpha * x ^ 2) atTop atTop :=
    hpowsq.const_mul_atTop halpha
  have hneg : Tendsto (fun x : ℝ => -(alpha * x ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hscaled
  have hneg' : Tendsto (fun x : ℝ => -alpha * x ^ 2) atTop atBot := by
    refine hneg.congr' ?_
    filter_upwards with x
    ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    exact (Real.tendsto_exp_atBot.comp hneg').congr'
      (Filter.Eventually.of_forall fun _ => rfl)
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hderivNeg hlim
  have hrewrite : (∫ x in Set.Ioi a, f' x) =
      (-2 * alpha) * (∫ x in Set.Ioi a, x * Real.exp (-alpha * x ^ 2)) := by
    calc
      _ = ∫ x in Set.Ioi a, (-2 * alpha) * (x * Real.exp (-alpha * x ^ 2)) := by
        apply integral_congr_ae
        filter_upwards with x
        simp [f', mul_assoc, mul_left_comm, mul_comm]
      _ = _ := integral_const_mul _ _
  rw [hrewrite] at hFTC
  change (-2 * alpha) * (∫ x in Set.Ioi a, x * Real.exp (-alpha * x ^ 2)) =
    0 - Real.exp (-alpha * a ^ 2) at hFTC
  have hcoef : (-2 * alpha) ≠ 0 := by positivity
  have hcomm : (∫ x in Set.Ioi a, x * Real.exp (-alpha * x ^ 2)) * (-2 * alpha) =
      -Real.exp (-alpha * a ^ 2) := by nlinarith [hFTC]
  have hsol := (eq_div_iff hcoef).2 hcomm
  convert hsol using 1 <;> field_simp [ne_of_gt halpha] <;> ring

private def gaussianLogKernel (alpha m x : ℝ) : ℝ :=
  Real.exp (-alpha * x ^ 2) *
    (if x < m then 1 + Real.log (m / x) else m / x)

private def gaussianTailWeight (alpha m x : ℝ) : ℝ :=
  if m ≤ x then Real.exp (-alpha * x ^ 2) * (x / m) else 0

private theorem integrable_gaussian_tail_weight (alpha m : ℝ)
    (halpha : 0 < alpha) (hm : 0 < m) :
    IntegrableOn (fun x : ℝ => gaussianTailWeight alpha m x) (Set.Ioi 0) := by
  have hmoment := integrable_gaussian_first_moment alpha halpha
  have hbound : IntegrableOn
      (fun x : ℝ => (1 / m) * (x * Real.exp (-alpha * x ^ 2))) (Set.Ioi 0) :=
    hmoment.const_mul (1 / m)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => gaussianTailWeight alpha m x)
      (volume.restrict (Set.Ioi 0)) := by
    have hmbl : Measurable (fun x : ℝ =>
        if m ≤ x then Real.exp (-alpha * x ^ 2) * (x / m) else 0) := by
      exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
    exact hmbl.aestronglyMeasurable
  apply hbound.mono' hmeas
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hx
  have hgauss : 0 ≤ Real.exp (-alpha * x ^ 2) := (Real.exp_pos _).le
  by_cases hmx : m ≤ x
  · have hnorm : ‖gaussianTailWeight alpha m x‖ =
        (1 / m) * (x * Real.exp (-alpha * x ^ 2)) := by
      rw [gaussianTailWeight, if_pos hmx, Real.norm_of_nonneg]
      · ring
      · positivity
    rw [hnorm]
  · simp [gaussianTailWeight, hmx]
    positivity

private theorem gaussian_tail_weight_integral (alpha m : ℝ)
    (halpha : 0 < alpha) (hm : 0 < m) :
    (∫ x in Set.Ioi (0 : ℝ), gaussianTailWeight alpha m x) =
      Real.exp (-alpha * m ^ 2) / (2 * alpha * m) := by
  have htailEq :
      (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun x => gaussianTailWeight alpha m x) x) =ᵐ[volume]
        (Set.Ioi m).indicator
          (fun x => Real.exp (-alpha * x ^ 2) * (x / m)) := by
    filter_upwards [Measure.ae_ne volume m] with x hxm
    by_cases hx : 0 < x
    · by_cases hmx : m ≤ x
      · have hlt : m < x := lt_of_le_of_ne hmx (Ne.symm hxm)
        simp [Set.indicator, hx, gaussianTailWeight, hmx, hlt]
      · have hxlt : x < m := lt_of_not_ge hmx
        have hxm' : ¬ m < x := not_lt.mpr hxlt.le
        simp [Set.indicator, hx, gaussianTailWeight, hmx, hxm']
    · have hmx : ¬ m ≤ x := by
        intro h
        have hxle : x ≤ 0 := le_of_not_gt hx
        linarith
      have hxle : x ≤ 0 := le_of_not_gt hx
      have hxlt : x < m := lt_of_le_of_lt hxle hm
      have hxm' : ¬ m < x := not_lt.mpr hxlt.le
      simp [Set.indicator, hx, gaussianTailWeight, hmx, hxm']
  have hmain : (∫ x in Set.Ioi (0 : ℝ), gaussianTailWeight alpha m x) =
      ∫ x in Set.Ioi m, Real.exp (-alpha * x ^ 2) * (x / m) := by
    calc
      _ = ∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator
          (fun x => gaussianTailWeight alpha m x) x := by
        rw [← integral_indicator measurableSet_Ioi]
      _ = ∫ x : ℝ, (Set.Ioi m).indicator
          (fun x => Real.exp (-alpha * x ^ 2) * (x / m)) x :=
        integral_congr_ae htailEq
      _ = _ := integral_indicator measurableSet_Ioi
  have hscaled : (∫ x in Set.Ioi m,
      Real.exp (-alpha * x ^ 2) * (x / m)) =
        (1 / m) * ∫ x in Set.Ioi m, x * Real.exp (-alpha * x ^ 2) := by
    calc
      _ = ∫ x in Set.Ioi m,
          (1 / m) * (x * Real.exp (-alpha * x ^ 2)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = _ := integral_const_mul _ _
  rw [hmain, hscaled,
    integral_gaussian_first_moment_tail alpha m hm halpha]
  field_simp [ne_of_gt hm, ne_of_gt halpha]
  <;> ring


private theorem gaussian_log_kernel_le_majorant (alpha m x : ℝ)
    (hm : 0 < m) (hx : 0 < x) :
    0 ≤ gaussianLogKernel alpha m x ∧
      gaussianLogKernel alpha m x ≤
        Real.exp (-alpha * x ^ 2) * (1 + Real.log (m / x)) +
          gaussianTailWeight alpha m x := by
  have hgauss : 0 < Real.exp (-alpha * x ^ 2) := Real.exp_pos _
  by_cases hxm : x < m
  · have hratio : 1 ≤ m / x := (one_le_div hx).2 (le_of_lt hxm)
    have hlog : 0 ≤ Real.log (m / x) := Real.log_nonneg hratio
    constructor
    · unfold gaussianLogKernel
      exact mul_nonneg hgauss.le (by positivity)
    · have htail : ¬ m ≤ x := not_le.mpr hxm
      simp [gaussianLogKernel, gaussianTailWeight, hxm, htail]
  · have hmx : m ≤ x := le_of_not_gt hxm
    have hratio : 0 < x / m := div_pos hx hm
    have hlogBound : Real.log (x / m) ≤ x / m - 1 :=
      Real.log_le_sub_one_of_pos hratio
    have hlogInv : Real.log (m / x) = -Real.log (x / m) := by
      have hratio' : m / x = (x / m)⁻¹ := by
        field_simp [ne_of_gt hx, ne_of_gt hm]
      rw [hratio', Real.log_inv]
    have hmdiv : m / x ≤ 1 := (div_le_iff₀ hx).2 (by linarith)
    have hfactor : m / x ≤ 1 + Real.log (m / x) + x / m := by
      rw [hlogInv]
      linarith
    constructor
    · unfold gaussianLogKernel
      rw [if_neg hxm]
      exact mul_nonneg hgauss.le (div_nonneg hm.le hx.le)
    · unfold gaussianLogKernel
      rw [if_neg hxm]
      rw [gaussianTailWeight, if_pos hmx]
      calc
        Real.exp (-alpha * x ^ 2) * (m / x) ≤
            Real.exp (-alpha * x ^ 2) *
              (1 + Real.log (m / x) + x / m) :=
          mul_le_mul_of_nonneg_left hfactor hgauss.le
        _ = Real.exp (-alpha * x ^ 2) * (1 + Real.log (m / x)) +
              Real.exp (-alpha * x ^ 2) * (x / m) := by ring

/-- The integral of the swapped kernel is bounded by the explicit logarithmic
Gaussian moment and the exact first-moment tail. -/
theorem gIntegral_interval_explicit_bound (m : ℕ) (hm : 0 < m) :
    (∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi / (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 +
            Real.log (2 * Real.pi / (m : ℝ))) +
        Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi) := by
  let alpha : ℝ := 2 * Real.pi / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hlog := integrable_gaussian_log_weight alpha (m : ℝ) halpha hmR
  have htail := integrable_gaussian_tail_weight alpha (m : ℝ) halpha hmR
  let logWeight : ℝ → ℝ := fun x =>
    Real.exp (-alpha * x ^ 2) * (1 + Real.log ((m : ℝ) / x))
  let tailWeight : ℝ → ℝ := fun x => gaussianTailWeight alpha (m : ℝ) x
  let kernel : ℝ → ℝ := fun x => gaussianLogKernel alpha (m : ℝ) x
  have hmajor : IntegrableOn (fun x : ℝ => logWeight x + tailWeight x)
      (Set.Ioi 0) := by
    exact hlog.add htail
  have hkernelMeas : AEStronglyMeasurable kernel
      (volume.restrict (Set.Ioi 0)) := by
    have hmbl : Measurable kernel := by
      dsimp [kernel, gaussianLogKernel]
      have hgauss : Measurable (fun x : ℝ => Real.exp (-alpha * x ^ 2)) := by
        fun_prop
      have hpiece : Measurable (fun x : ℝ =>
          if x < (m : ℝ) then 1 + Real.log ((m : ℝ) / x) else (m : ℝ) / x) := by
        exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
      exact hgauss.mul hpiece
    exact hmbl.aestronglyMeasurable
  have hkernel : IntegrableOn kernel (Set.Ioi 0) := by
    apply hmajor.mono' hkernelMeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hbound := gaussian_log_kernel_le_majorant alpha (m : ℝ) x hmR hx
    change ‖kernel x‖ ≤ logWeight x + tailWeight x
    rw [Real.norm_of_nonneg (by simpa [kernel] using hbound.1)]
    simpa [kernel, logWeight, tailWeight] using hbound.2
  have hpoint : kernel ≤ᵐ[volume.restrict (Set.Ioi 0)]
      (fun x => logWeight x + tailWeight x) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact (gaussian_log_kernel_le_majorant alpha (m : ℝ) x hmR hx).2
  have hkernelInt : (∫ x in Set.Ioi (0 : ℝ), kernel x) ≤
      ∫ x in Set.Ioi (0 : ℝ), logWeight x + tailWeight x :=
    integral_mono_ae hkernel hmajor hpoint
  have hswap := gIntegral_interval_swap_kernel m hm
  have hswapKernel : (∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a) =
      ∫ x in Set.Ioi (0 : ℝ), kernel x := by
    rw [hswap]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [kernel, gaussianLogKernel, gaussianDensity, alpha]
  have hlogValue : (∫ x in Set.Ioi (0 : ℝ), logWeight x) =
      Real.sqrt Real.pi / (2 * Real.sqrt alpha) * (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi / (4 * Real.sqrt alpha) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 + Real.log alpha) := by
    dsimp [logWeight]
    exact integral_gaussian_log_weight alpha (m : ℝ) halpha hmR
  have htailValue : (∫ x in Set.Ioi (0 : ℝ), tailWeight x) =
      Real.exp (-alpha * (m : ℝ) ^ 2) / (2 * alpha * (m : ℝ)) := by
    dsimp [tailWeight]
    exact gaussian_tail_weight_integral alpha (m : ℝ) halpha hmR
  have hsum : (∫ x in Set.Ioi (0 : ℝ), logWeight x + tailWeight x) =
      (∫ x in Set.Ioi (0 : ℝ), logWeight x) +
        ∫ x in Set.Ioi (0 : ℝ), tailWeight x := by
    rw [integral_add hlog htail]
  have hboundAlpha : (∫ a in (0 : ℝ)..(m : ℝ), gIntegral m a) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt alpha) * (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi / (4 * Real.sqrt alpha) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 + Real.log alpha) +
        Real.exp (-alpha * (m : ℝ) ^ 2) / (2 * alpha * (m : ℝ)) := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ), kernel x := hswapKernel
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), logWeight x + tailWeight x := hkernelInt
      _ = (∫ x in Set.Ioi (0 : ℝ), logWeight x) +
          ∫ x in Set.Ioi (0 : ℝ), tailWeight x := hsum
      _ = _ := by rw [hlogValue, htailValue]
  have hden : 2 * (2 * Real.pi / (m : ℝ)) * (m : ℝ) = 4 * Real.pi := by
    field_simp [ne_of_gt hmR]
    <;> ring
  have hexp : -(2 * Real.pi / (m : ℝ)) * (m : ℝ) ^ 2 =
      -2 * Real.pi * (m : ℝ) := by
    field_simp [ne_of_gt hmR]
    <;> ring
  have hfinal :
      Real.sqrt Real.pi / (2 * Real.sqrt alpha) * (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi / (4 * Real.sqrt alpha) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 + Real.log alpha) +
        Real.exp (-alpha * (m : ℝ) ^ 2) / (2 * alpha * (m : ℝ)) =
      Real.sqrt Real.pi / (2 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (1 + Real.log (m : ℝ)) +
        Real.sqrt Real.pi / (4 * Real.sqrt (2 * Real.pi / (m : ℝ))) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 +
            Real.log (2 * Real.pi / (m : ℝ))) +
        Real.exp (-2 * Real.pi * (m : ℝ)) / (4 * Real.pi) := by
    dsimp [alpha]
    rw [hexp, hden]
  exact hboundAlpha.trans_eq hfinal

private def logTenSeriesTerm (k : ℕ) : ℝ :=
  (2 : ℝ) * (1 / (2 * k + 1)) * ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)

private theorem log_ten_lower_bound :
    (23025 / 10000 : ℝ) < Real.log 10 := by
  have hs := Real.hasSum_log_one_add (a := (9 : ℝ)) (by norm_num)
  have hpartial :
      (∑ k ∈ Finset.range 100, logTenSeriesTerm k) ≤ Real.log 10 := by
    calc
      _ ≤ ∑' k : ℕ, logTenSeriesTerm k := by
        change (∑ k ∈ Finset.range 100,
            (2 : ℝ) * (1 / (2 * k + 1)) *
              ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)) ≤ _
        exact hs.summable.sum_le_tsum (Finset.range 100) (by
          intro k hk
          positivity)
      _ = Real.log 10 := by
        change (∑' k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) *
            ((9 : ℝ) / (9 + 2)) ^ (2 * k + 1)) = _
        simpa only [show (1 : ℝ) + 9 = 10 by norm_num] using hs.tsum_eq
  have hnum : (23025 / 10000 : ℝ) <
      ∑ k ∈ Finset.range 100, logTenSeriesTerm k := by
    norm_num [logTenSeriesTerm, Finset.sum_range_succ]
  exact hnum.trans_le hpartial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem harmonic_1000_upper_bound :
    (harmonic 1000 : ℝ) < 74855 / 10000 := by
  norm_num [harmonic]

private theorem eulerMascheroni_upper_bound :
    Real.eulerMascheroniConstant < 578 / 1000 := by
  have hgamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1000
  have hseq : Real.eulerMascheroniSeq' 1000 =
      (harmonic 1000 : ℝ) - Real.log 1000 := by
    change (if (1000 : ℕ) = 0 then 2 else
      (harmonic 1000 : ℝ) - Real.log 1000) = _
    rw [if_neg (by norm_num : (1000 : ℕ) ≠ 0)]
  have hlog : (69075 / 10000 : ℝ) < Real.log 1000 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    have := log_ten_lower_bound
    nlinarith
  rw [hseq] at hgamma
  have hH := harmonic_1000_upper_bound
  nlinarith

end DirichletHeat.C0.UniformC0LogBound
