import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Gaussian logarithmic moment for the uniform `C₀` estimate

This file derives the logarithmic Gaussian moment used in the manuscript from
the derivative of the Gamma integral.  The convergence needed for every
change of variables is proved from local integrability and explicit endpoint
majorants.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace DirichletHeat.C0.GaussianLogMoment

private lemma HasDerivAt.complex_of_real_test {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
    (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ s : ℝ, f ↑s = ↑(g s)) :
    HasDerivAt f ↑g' s := by
  refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
  rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
  exact hg.ofReal_comp.deriv

private lemma log_exp_neg_localIntegrable :
    LocallyIntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (by
      intro t ht
      simp [ne_of_gt (mem_Ioi.mp ht)])
  have hexp : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) :=
    continuous_neg.continuousOn.rexp
  exact (hlog.mul hexp).locallyIntegrableOn measurableSet_Ioi

private lemma log_exp_neg_top_bound :
    (fun t : ℝ => Real.log t * Real.exp (-t)) =O[atTop] (fun t => t ^ (-2 : ℝ)) := by
  have hlog : (fun t : ℝ => Real.log t) =O[atTop] (fun t => t ^ (1 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num)).isBigO
  have hexp : (fun t : ℝ => Real.exp (-t)) =O[atTop] (fun t => t ^ (-3 : ℝ)) := by
    simpa only [neg_one_mul] using
      (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-3)).isBigO
  have h := hlog.mul hexp
  have heq : (fun t : ℝ => t ^ (1 : ℝ) * t ^ (-3 : ℝ)) =ᶠ[atTop]
      fun t => t ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    calc
      t ^ (1 : ℝ) * t ^ (-3 : ℝ) = t ^ ((1 : ℝ) + (-3 : ℝ)) := by
        rw [← Real.rpow_add htpos]
      _ = t ^ (-2 : ℝ) := by norm_num
  exact h.congr' Filter.EventuallyEq.rfl heq

private lemma log_exp_neg_zero_bound :
    (fun t : ℝ => Real.log t * Real.exp (-t)) =O[𝓝[>] (0 : ℝ)]
      (fun t => t ^ (-(1 / 4 : ℝ))) := by
  have hlog : (fun t : ℝ => Real.log t) =o[𝓝[>] (0 : ℝ)]
      (fun t => t ^ (-1 / 4 : ℝ)) :=
    isLittleO_log_rpow_nhdsGT_zero (by norm_num : (-1 / 4 : ℝ) < 0)
  have hexp : (fun t : ℝ => Real.exp (-t)) =O[𝓝[>] (0 : ℝ)]
      (fun _ => (1 : ℝ)) := by
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ‖Real.exp (-t)‖ ≤ ‖(1 : ℝ)‖ := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    exact Asymptotics.IsBigO.of_bound 1 (by simpa using hbound)
  have h := hlog.isBigO.mul hexp
  convert h using 1 <;> norm_num

private theorem log_exp_neg_mellin_integrable (s : ℝ)
    (hsTop : s < 2) (hsBot : 1 / 4 < s) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * (Real.log t * Real.exp (-t))) (Ioi 0) :=
  mellin_convergent_of_isBigO_scalar log_exp_neg_localIntegrable
    log_exp_neg_top_bound hsTop log_exp_neg_zero_bound hsBot

private theorem log_gamma_mellin_half :
    (∫ t : ℝ in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) *
      (Real.log t * Real.exp (-t))) =
      -Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2) := by
  let c : ℝ := -Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2)
  have hreal := Real.hasDerivAt_Gamma_one_half
  have hdiff : DifferentiableAt ℂ Complex.Gamma (1 / 2 : ℝ) := by
    apply Complex.differentiableAt_Gamma
    intro n h
    have hr : (1 / 2 : ℝ) = -(n : ℝ) := by exact_mod_cast h
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hGamma : HasDerivAt Complex.Gamma (c : ℂ) (1 / 2 : ℂ) := by
    have h := HasDerivAt.complex_of_real_test hdiff hreal Complex.Gamma_ofReal
    simpa [c] using h
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hset : (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have heq : Complex.Gamma =ᶠ[𝓝 (1 / 2 : ℂ)] Complex.GammaIntegral := by
    filter_upwards [hop.mem_nhds hset] with z hz
    exact Complex.Gamma_eq_integral hz
  have hGammaI := hGamma.congr_of_eventuallyEq heq.symm
  have hInt := Complex.hasDerivAt_GammaIntegral (s := (1 / 2 : ℂ)) (by norm_num)
  have hEqInt : (c : ℂ) =
      ∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
        ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) :=
    HasDerivAt.unique hGammaI hInt
  apply Complex.ofReal_inj.mp
  calc
    ((∫ t : ℝ in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) *
        (Real.log t * Real.exp (-t)) : ℝ) : ℂ) =
      ∫ t : ℝ in Ioi (0 : ℝ), (((t ^ (-1 / 2 : ℝ) *
        (Real.log t * Real.exp (-t)) : ℝ) : ℂ)) := by
      exact (integral_ofReal (f := fun t : ℝ => t ^ (-1 / 2 : ℝ) *
        (Real.log t * Real.exp (-t))) (μ := volume.restrict (Ioi (0 : ℝ)))).symm
    _ = ∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
        ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [show ((1 / 2 : ℂ) - 1) = (↑(-1 / 2 : ℝ)) by norm_num]
      push_cast
      rw [show (-1 / 2 : ℂ) = (↑(-1 / 2 : ℝ)) by norm_num, Complex.ofReal_cpow ht0]
    _ = c := hEqInt.symm

private theorem log_exp_neg_half_integrable :
    IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) *
      (Real.log t * Real.exp (-t))) (Ioi 0) := by
  simpa only [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] using
    log_exp_neg_mellin_integrable (1 / 2) (by norm_num) (by norm_num)

/-- The first logarithmic Gaussian moment, obtained by differentiating the
Gamma integral at one half. -/
theorem integral_log_gaussian_Ioi :
    (∫ x : ℝ in Ioi (0 : ℝ), Real.log x * Real.exp (-x ^ 2)) =
      -(Real.sqrt Real.pi / 4) *
        (Real.eulerMascheroniConstant + 2 * Real.log 2) := by
  have hsubst := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ => t ^ (-1 / 2 : ℝ) * (Real.log t * Real.exp (-t)))
    (p := (2 : ℝ)) (by norm_num)
  have hpoint : ∀ x : ℝ, 0 < x → (2 * x ^ (2 - 1)) *
      ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
        (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) =
      4 * (Real.log x * Real.exp (-x ^ 2)) := by
    intro x hx
    have hpow : (x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) = x⁻¹ := by
      rw [← Real.rpow_mul (le_of_lt hx)]
      norm_num
      exact Real.rpow_neg_one x
    change (2 * x ^ (1 : ℕ)) *
        ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
          (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) = _
    simp only [pow_one]
    rw [hpow, Real.log_rpow hx]
    norm_num [pow_two]
    field_simp [hx.ne']
    ring
  have hsubst' : (∫ x : ℝ in Ioi (0 : ℝ),
      4 * (Real.log x * Real.exp (-x ^ 2))) =
      ∫ t : ℝ in Ioi (0 : ℝ),
        t ^ (-1 / 2 : ℝ) * (Real.log t * Real.exp (-t)) := by
    calc
      _ = ∫ x : ℝ in Ioi (0 : ℝ), (2 * x ^ (2 - 1)) *
          ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
            (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact (hpoint x (mem_Ioi.mp hx)).symm
      _ = _ := by
        convert hsubst using 1 <;> norm_num [smul_eq_mul]
  rw [integral_const_mul] at hsubst'
  rw [log_gamma_mellin_half] at hsubst'
  have hval := hsubst'.symm
  norm_num at hval ⊢
  linarith

private theorem integrable_log_gaussian_Ioi :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-x ^ 2)) (Ioi 0) := by
  have hsub := (integrableOn_Ioi_comp_rpow_iff
    (f := fun t : ℝ => t ^ (-1 / 2 : ℝ) * (Real.log t * Real.exp (-t)))
    (p := (2 : ℝ)) (by norm_num)).2 log_exp_neg_half_integrable
  have hpoint : ∀ x : ℝ, 0 < x →
      (2 * x ^ (2 - 1)) *
        ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
          (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) =
        4 * (Real.log x * Real.exp (-x ^ 2)) := by
    intro x hx
    have hpow : (x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) = x⁻¹ := by
      rw [← Real.rpow_mul (le_of_lt hx)]
      norm_num
      exact Real.rpow_neg_one x
    change (2 * x ^ (1 : ℕ)) *
        ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
          (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) = _
    simp only [pow_one]
    rw [hpow, Real.log_rpow hx]
    norm_num [pow_two]
    field_simp [hx.ne']
    ring
  have hcongr : (fun x : ℝ =>
      (|((2 : ℝ))| * x ^ ((2 : ℝ) - 1)) •
        ((x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) *
          (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ)))))) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => 4 * (Real.log x * Real.exp (-x ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul,
      show (2 : ℝ) - 1 = 1 by norm_num] using
      hpoint x (mem_Ioi.mp hx)
  have hmul : IntegrableOn (fun x : ℝ =>
      4 * (Real.log x * Real.exp (-x ^ 2))) (Ioi 0) := by
    exact hsub.congr hcongr
  have hscaled := hmul.const_mul (1 / 4)
  have heq : (fun x : ℝ => (1 / 4 : ℝ) *
      (4 * (Real.log x * Real.exp (-x ^ 2)))) =
      (fun x => Real.log x * Real.exp (-x ^ 2)) := by
    funext x
    ring
  exact hscaled.congr (Filter.Eventually.of_forall fun x => congrFun heq x)

/-- Scaling the differentiated Gamma integral gives the logarithmic Gaussian
moment for every positive quadratic coefficient. -/
theorem integral_log_gaussian_scaled (alpha : ℝ) (halpha : 0 < alpha) :
    (∫ x : ℝ in Ioi (0 : ℝ), Real.log x * Real.exp (-alpha * x ^ 2)) =
      -(Real.sqrt Real.pi / (4 * Real.sqrt alpha)) *
        (Real.eulerMascheroniConstant + 2 * Real.log 2 + Real.log alpha) := by
  let b : ℝ := Real.sqrt alpha
  have hb : 0 < b := Real.sqrt_pos.2 halpha
  have hb2 : b ^ 2 = alpha := Real.sq_sqrt halpha.le
  have hbaseInt := integrable_log_gaussian_Ioi
  have hgauss : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2)) (Ioi 0) := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff).2 (by norm_num : (0:ℝ) < 1)
    simpa [neg_mul] using h
  have hscaledInt : IntegrableOn
      (fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2)) (Ioi 0) := by
    have hpoint : (fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2)) =ᵐ[
        volume.restrict (Ioi 0)]
        (fun v => Real.log v * Real.exp (-v ^ 2) -
          Real.log b * Real.exp (-v ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.log_div (ne_of_gt (mem_Ioi.mp hv)) (ne_of_gt hb)]
      ring
    have hsum : IntegrableOn
        (fun v : ℝ => Real.log v * Real.exp (-v ^ 2) -
          Real.log b * Real.exp (-v ^ 2)) (Ioi 0) := by
      exact hbaseInt.sub (hgauss.const_mul (Real.log b))
    exact hsum.congr hpoint.symm
  have hchange := integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2)) (0 : ℝ) hb
  have hchange' : (∫ x : ℝ in Ioi (0 : ℝ),
      Real.log (b * x / b) * Real.exp (-(b * x) ^ 2)) =
      b⁻¹ * ∫ v : ℝ in Ioi (0 : ℝ),
        Real.log (v / b) * Real.exp (-v ^ 2) := by
    simpa [smul_eq_mul] using hchange
  have hleft : (∫ x : ℝ in Ioi (0 : ℝ),
      Real.log (b * x / b) * Real.exp (-(b * x) ^ 2)) =
      ∫ x : ℝ in Ioi (0 : ℝ), Real.log x * Real.exp (-alpha * x ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    change Real.log (b * x / b) * Real.exp (-(b * x) ^ 2) = _
    have hcancel : b * x / b = x := by field_simp [ne_of_gt hb]
    have hsq : (b * x) ^ 2 = alpha * x ^ 2 := by rw [mul_pow, hb2]
    rw [hcancel, hsq]
    congr 1
    congr 1
    ring
  have hright : (∫ v : ℝ in Ioi (0 : ℝ),
      Real.log (v / b) * Real.exp (-v ^ 2)) =
      (∫ v : ℝ in Ioi (0 : ℝ), Real.log v * Real.exp (-v ^ 2)) -
        Real.log b * (∫ v : ℝ in Ioi (0 : ℝ), Real.exp (-v ^ 2)) := by
    calc
      _ = ∫ v : ℝ in Ioi (0 : ℝ),
          (Real.log v - Real.log b) * Real.exp (-v ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        change Real.log (v / b) * Real.exp (-v ^ 2) = _
        rw [Real.log_div (ne_of_gt (mem_Ioi.mp hv)) (ne_of_gt hb)]
      _ = _ := by
        calc
          _ = ∫ v : ℝ in Ioi (0 : ℝ),
              (Real.log v * Real.exp (-v ^ 2) - Real.log b * Real.exp (-v ^ 2)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro v hv
            ring
          _ = _ := by
            rw [integral_sub hbaseInt (hgauss.const_mul (Real.log b)),
              integral_const_mul]
  rw [hleft, hright, integral_log_gaussian_Ioi] at hchange'
  have hgaussValue : (∫ v : ℝ in Ioi (0 : ℝ), Real.exp (-v ^ 2)) =
      Real.sqrt Real.pi / 2 := by
    simpa [neg_mul] using (integral_gaussian_Ioi (1 : ℝ))
  rw [hgaussValue, Real.log_sqrt halpha.le] at hchange'
  have hsqrt : b = Real.sqrt alpha := rfl
  rw [hsqrt] at hchange'
  have hnonzero : Real.sqrt alpha ≠ 0 := ne_of_gt (Real.sqrt_pos.2 halpha)
  have hgoal := hchange'
  field_simp [hnonzero] at hgoal ⊢
  nlinarith [hgoal]

private theorem integrable_log_gaussian_scaled (alpha : ℝ) (halpha : 0 < alpha) :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-alpha * x ^ 2)) (Ioi 0) := by
  let b : ℝ := Real.sqrt alpha
  have hb : 0 < b := Real.sqrt_pos.2 halpha
  have hb2 : b ^ 2 = alpha := Real.sq_sqrt halpha.le
  have hbaseInt := integrable_log_gaussian_Ioi
  have hgauss : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2)) (Ioi 0) := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff).2 (by norm_num : (0:ℝ) < 1)
    simpa [neg_mul] using h
  have hscaledInt : IntegrableOn
      (fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2)) (Ioi 0) := by
    have hpoint : (fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2)) =ᵐ[
        volume.restrict (Ioi 0)]
        (fun v => Real.log v * Real.exp (-v ^ 2) -
          Real.log b * Real.exp (-v ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      change Real.log (v / b) * Real.exp (-v ^ 2) = _
      rw [Real.log_div (ne_of_gt (mem_Ioi.mp hv)) (ne_of_gt hb)]
      ring
    have hsum : IntegrableOn
        (fun v : ℝ => Real.log v * Real.exp (-v ^ 2) -
          Real.log b * Real.exp (-v ^ 2)) (Ioi 0) :=
      hbaseInt.sub (hgauss.const_mul (Real.log b))
    exact hsum.congr hpoint.symm
  have hchange := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ => Real.log (v / b) * Real.exp (-v ^ 2))
      (c := 0) hb).2 (by simpa using hscaledInt)
  have hcongr : (fun x : ℝ => Real.log (b * x / b) * Real.exp (-(b * x) ^ 2)) =ᵐ[
      volume.restrict (Ioi 0)]
      (fun x => Real.log x * Real.exp (-alpha * x ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := mem_Ioi.mp hx
    change Real.log (b * x / b) * Real.exp (-(b * x) ^ 2) = _
    have hcancel : b * x / b = x := by field_simp [ne_of_gt hb]
    have hsq : (b * x) ^ 2 = alpha * x ^ 2 := by rw [mul_pow, hb2]
    rw [hcancel, hsq]
    congr 1
    congr 1
    ring
  exact hchange.congr hcongr


/-- Integrability of the logarithmic Gaussian weight, proved from the separate
Gaussian and logarithmic Gaussian integrability estimates. -/
theorem integrable_gaussian_log_weight (alpha m : ℝ) (halpha : 0 < alpha)
    (hm : 0 < m) :
    IntegrableOn (fun x : ℝ => Real.exp (-alpha * x ^ 2) *
      (1 + Real.log (m / x))) (Ioi 0) := by
  have hgauss : IntegrableOn (fun x : ℝ => Real.exp (-alpha * x ^ 2)) (Ioi 0) := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff).2 halpha
    simpa [neg_mul] using h
  have hlog := integrable_log_gaussian_scaled alpha halpha
  have hsum : IntegrableOn (fun x : ℝ =>
      Real.exp (-alpha * x ^ 2) + Real.log m * Real.exp (-alpha * x ^ 2) -
        Real.log x * Real.exp (-alpha * x ^ 2)) (Ioi 0) := by
    exact (hgauss.add (hgauss.const_mul (Real.log m))).sub hlog
  apply hsum.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := mem_Ioi.mp hx
  have hmne : m ≠ 0 := ne_of_gt hm
  rw [Real.log_div hmne hxpos.ne']
  ring

/-- The Gaussian logarithmic weight that appears after applying Tonelli to the
integral of `gIntegral`. -/
theorem integral_gaussian_log_weight (alpha m : ℝ) (halpha : 0 < alpha) (hm : 0 < m) :
    (∫ x : ℝ in Ioi (0 : ℝ),
      Real.exp (-alpha * x ^ 2) * (1 + Real.log (m / x))) =
      Real.sqrt Real.pi / (2 * Real.sqrt alpha) * (1 + Real.log m) +
        Real.sqrt Real.pi / (4 * Real.sqrt alpha) *
          (Real.eulerMascheroniConstant + 2 * Real.log 2 + Real.log alpha) := by
  have hgauss : IntegrableOn (fun x : ℝ => Real.exp (-alpha * x ^ 2)) (Ioi 0) := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff).2 halpha
    simpa [neg_mul] using h
  have hlog := integrable_log_gaussian_scaled alpha halpha
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm
  have hdecomp : (∫ x : ℝ in Ioi (0 : ℝ),
      Real.exp (-alpha * x ^ 2) * (1 + Real.log (m / x))) =
      (∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-alpha * x ^ 2)) +
        Real.log m * (∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-alpha * x ^ 2)) -
          ∫ x : ℝ in Ioi (0 : ℝ), Real.log x * Real.exp (-alpha * x ^ 2) := by
    calc
      _ = ∫ x : ℝ in Ioi (0 : ℝ),
          (Real.exp (-alpha * x ^ 2) + Real.log m * Real.exp (-alpha * x ^ 2) -
            Real.log x * Real.exp (-alpha * x ^ 2)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hxpos : 0 < x := mem_Ioi.mp hx
        change Real.exp (-alpha * x ^ 2) * (1 + Real.log (m / x)) = _
        rw [Real.log_div hmne hxpos.ne']
        ring
      _ = _ := by
        rw [integral_sub
          (integrableOn_congr_fun (by
            intro x hx
            rfl) measurableSet_Ioi |>.mpr (hgauss.add (hgauss.const_mul (Real.log m))))
          hlog]
        rw [integral_add hgauss (hgauss.const_mul (Real.log m)), integral_const_mul]
  have hgaussValue : (∫ x : ℝ in Ioi (0 : ℝ), Real.exp (-alpha * x ^ 2)) =
      Real.sqrt Real.pi / (2 * Real.sqrt alpha) := by
    rw [integral_gaussian_Ioi, Real.sqrt_div (by positivity : 0 ≤ Real.pi) alpha]
    ring
  rw [hdecomp, hgaussValue, integral_log_gaussian_scaled alpha halpha]
  ring

end DirichletHeat.C0.GaussianLogMoment
