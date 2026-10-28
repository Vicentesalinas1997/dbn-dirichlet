import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import C0.UniformC0Elementary

/-!
# Gaussian integral of the finite majorant for `C₀`

This file integrates the finite majorant `omega` from
`UniformC0Elementary`.  It reduces the half-line Gaussian integral to the
constant Gaussian term and the reciprocal-distance integrals denoted by
`g_m` in the manuscript.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.UniformC0Integral

open MeasureTheory
open DirichletHeat.C0.UniformC0Elementary

/-- The Gaussian density in the contour estimate. -/
def gaussianDensity (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2))

/-- The integral representation of `g_m(a)` in the manuscript. -/
def gIntegral (m : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x / max x a

private theorem gaussian_integrable (m : ℕ) (hm : 0 < m) :
    Integrable (gaussianDensity m) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcoef : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  change IntegrableOn (fun x : ℝ =>
    Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2))) (Set.Ioi 0)
  simpa [gaussianDensity, neg_mul] using
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hcoef)

private theorem gaussian_mul_omegaTerm_comp_integrable (m : ℕ) (hm : 0 < m)
    (u : ℝ → ℝ) (hu : Measurable u) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => gaussianDensity m x * omegaTerm (u x) a)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hgauss := gaussian_integrable m hm
  have hbound : Integrable (fun x : ℝ => (1 / a) * gaussianDensity m x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hgauss.const_mul (1 / a)
  have hg : Measurable (gaussianDensity m) := by
    change Measurable (fun x : ℝ =>
      Real.exp (-((2 * Real.pi / (m : ℝ)) * x ^ 2)))
    fun_prop
  have hden : Measurable (fun x : ℝ => max (u x) a) := hu.max measurable_const
  have hrecip : Measurable (fun x : ℝ => 1 / max (u x) a) :=
    measurable_const.div hden
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => gaussianDensity m x * omegaTerm (u x) a)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change AEStronglyMeasurable
      (fun x : ℝ => gaussianDensity m x * (1 / max (u x) a)) _
    exact (hg.mul hrecip).aestronglyMeasurable
  apply hbound.mono' hmeas
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hax : 0 < max (u x) a := lt_of_lt_of_le ha (le_max_right (u x) a)
  have hrecip' : 1 / max (u x) a ≤ 1 / a :=
    one_div_le_one_div_of_le ha (le_max_right (u x) a)
  have hg : 0 ≤ gaussianDensity m x := (Real.exp_pos _).le
  have hval : gaussianDensity m x * omegaTerm (u x) a ≤
      (1 / a) * gaussianDensity m x := by
    dsimp [omegaTerm]
    calc
      gaussianDensity m x * (1 / max (u x) a) ≤ gaussianDensity m x * (1 / a) :=
        mul_le_mul_of_nonneg_left hrecip' hg
      _ = (1 / a) * gaussianDensity m x := by ring
  have hleft : 0 ≤ gaussianDensity m x * omegaTerm (u x) a :=
    mul_nonneg hg (by dsimp [omegaTerm]; positivity)
  have hright : 0 ≤ (1 / a) * gaussianDensity m x :=
    mul_nonneg (by positivity) hg
  change ‖gaussianDensity m x * omegaTerm (u x) a‖ ≤
    (1 / a) * gaussianDensity m x
  rw [Real.norm_eq_abs, abs_of_nonneg hleft]
  exact hval

private theorem gaussian_const_integrable (m : ℕ) (hm : 0 < m) (c : ℝ) :
    Integrable (fun x : ℝ => gaussianDensity m x * c)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  simpa [mul_comm] using (gaussian_integrable m hm).const_mul c

private theorem gaussian_omega_integrable (m : ℕ) (hm : 0 < m) :
    Integrable (fun x : ℝ => gaussianDensity m x * omega m (x / Real.sqrt 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hconst := gaussian_const_integrable m hm c
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => gaussianDensity m x *
        omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    exact gaussian_mul_omegaTerm_comp_integrable m hm
      (fun x => x / Real.sqrt 2) (by fun_prop) _ (by positivity)
  have hsum : Integrable
      (fun x : ℝ => ∑ j ∈ Finset.range m,
        gaussianDensity m x *
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    exact hterms j hj
  have htail : Integrable
      (fun x : ℝ => gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have heq : (fun x : ℝ => gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) =
        fun x => 2 * ∑ j ∈ Finset.range m,
          gaussianDensity m x *
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
      funext x
      calc
        gaussianDensity m x * (2 * ∑ j ∈ Finset.range m,
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
            = 2 * (gaussianDensity m x * ∑ j ∈ Finset.range m,
              omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by ring
        _ = 2 * ∑ j ∈ Finset.range m,
              gaussianDensity m x *
                omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
          rw [Finset.mul_sum]
    rw [heq]
    exact hsum.const_mul 2
  have hsplit : (fun x : ℝ => gaussianDensity m x * omega m (x / Real.sqrt 2)) =
      (fun x => gaussianDensity m x * c) +
      (fun x => gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) := by
    funext x
    simp [c, omega, mul_add]
  rw [hsplit]
  exact hconst.add htail

/-- The Gaussian integral of `omega` reduces to the constant term and the
individual reciprocal-distance integrals `g_m(j+1/2)`. -/
theorem integral_gaussian_mul_omega (m : ℕ) (hm : 0 < m) :
    (∫ x in Set.Ioi (0 : ℝ),
      gaussianDensity m x * omega m (x / Real.sqrt 2)) =
      (Real.pi * (m.totient : ℝ) / (m : ℝ)) *
          (Real.sqrt (Real.pi / (2 * Real.pi / (m : ℝ))) / 2) +
        2 * Real.sqrt 2 *
          ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hgauss := gaussian_integrable m hm
  have htail := gaussian_omega_integrable m hm
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => gaussianDensity m x *
        omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    exact gaussian_mul_omegaTerm_comp_integrable m hm
      (fun x => x / Real.sqrt 2) (by fun_prop) _ (by positivity)
  have hfirst : Integrable (fun x : ℝ => gaussianDensity m x * c)
      (volume.restrict (Set.Ioi (0 : ℝ))) := gaussian_const_integrable m hm c
  have hsplit : (fun x : ℝ => gaussianDensity m x * omega m (x / Real.sqrt 2)) =
      (fun x => gaussianDensity m x * c) +
      (fun x => gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) := by
    funext x
    simp [c, omega, mul_add]
  have hsum : Integrable (fun x : ℝ => ∑ j ∈ Finset.range m,
      gaussianDensity m x *
        omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    exact hterms j hj
  have htail' : Integrable (fun x : ℝ => gaussianDensity m x *
      (2 * ∑ j ∈ Finset.range m,
        omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have heq : (fun x : ℝ => gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) =
        fun x => 2 * ∑ j ∈ Finset.range m,
          gaussianDensity m x *
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
      funext x
      calc
        gaussianDensity m x * (2 * ∑ j ∈ Finset.range m,
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
            = 2 * (gaussianDensity m x * ∑ j ∈ Finset.range m,
              omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by ring
        _ = 2 * ∑ j ∈ Finset.range m,
              gaussianDensity m x *
                omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
          rw [Finset.mul_sum]
    rw [heq]
    exact hsum.const_mul 2
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hsplit x)]
  change (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x * c + gaussianDensity m x *
      (2 * ∑ j ∈ Finset.range m,
        omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) = _
  rw [integral_add hfirst htail']
  have hcoef : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hgaussValue : (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x) =
      Real.sqrt (Real.pi / (2 * Real.pi / (m : ℝ))) / 2 := by
    simpa [gaussianDensity] using integral_gaussian_Ioi (2 * Real.pi / (m : ℝ))
  have hfirstValue : (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x * c) =
      c * (Real.sqrt (Real.pi / (2 * Real.pi / (m : ℝ))) / 2) := by
    rw [integral_mul_const, hgaussValue]
    ring
  have hsumIntegral : (∫ x in Set.Ioi (0 : ℝ),
      gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) =
      2 * Real.sqrt 2 * ∑ j ∈ Finset.range m,
        gIntegral m ((j : ℝ) + 1 / 2) := by
    have hsumInt := integral_finsetSum (Finset.range m) hterms
    have hpoint : ∀ x : ℝ, gaussianDensity m x *
        (2 * ∑ j ∈ Finset.range m,
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) =
        2 * ∑ j ∈ Finset.range m,
          gaussianDensity m x *
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
      intro x
      calc
        gaussianDensity m x * (2 * ∑ j ∈ Finset.range m,
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))
            = 2 * (gaussianDensity m x * ∑ j ∈ Finset.range m,
              omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by ring
        _ = 2 * ∑ j ∈ Finset.range m,
              gaussianDensity m x *
                omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
          rw [Finset.mul_sum]
    rw [show (∫ x in Set.Ioi (0 : ℝ),
        gaussianDensity m x *
          (2 * ∑ j ∈ Finset.range m,
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2))) =
        2 * ∑ j ∈ Finset.range m,
          (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x *
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) by
        calc
          _ = ∫ x in Set.Ioi (0 : ℝ), 2 * ∑ j ∈ Finset.range m,
                gaussianDensity m x *
                  omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            exact hpoint x
          _ = 2 * ∫ x in Set.Ioi (0 : ℝ),
                ∑ j ∈ Finset.range m,
                  gaussianDensity m x *
                    omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
            rw [integral_const_mul]
          _ = 2 * ∑ j ∈ Finset.range m,
                (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x *
                  omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by
            rw [hsumInt]]
    have htermValue : ∀ j ∈ Finset.range m,
        (∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x *
          omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2)) =
          Real.sqrt 2 * gIntegral m ((j : ℝ) + 1 / 2) := by
      intro j hj
      let a : ℝ := (j : ℝ) + 1 / 2
      have ha : 0 < a := by dsimp [a]; positivity
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hmax : ∀ x : ℝ,
          max (x / Real.sqrt 2) (a / Real.sqrt 2) = max x a / Real.sqrt 2 :=
        fun x => max_div_div_right hs.le x a
      have hpoint' : (fun x : ℝ => gaussianDensity m x *
          omegaTerm (x / Real.sqrt 2) (a / Real.sqrt 2)) =
          fun x => Real.sqrt 2 * (gaussianDensity m x / max x a) := by
        funext x
        dsimp [omegaTerm]
        rw [hmax x]
        have hmaxpos : 0 < max x a := lt_of_lt_of_le ha (le_max_right x a)
        field_simp [ne_of_gt hmaxpos, ne_of_gt hs]
      rw [hpoint', integral_const_mul]
      rfl
    calc
      2 * ∑ j ∈ Finset.range m,
          ∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x *
            omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) =
          ∑ j ∈ Finset.range m, 2 *
            ∫ x in Set.Ioi (0 : ℝ), gaussianDensity m x *
              omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
        rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range m, (2 * Real.sqrt 2) *
            gIntegral m ((j : ℝ) + 1 / 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [htermValue j hj]
        ring
      _ = 2 * Real.sqrt 2 *
          ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) := by
        rw [Finset.mul_sum]
  rw [hfirstValue, hsumIntegral]

/-- The normalization by `1/π` in the contour estimate turns the constant
Gaussian term into the first term in the manuscript's formula for
`B_m^star`. -/
theorem normalized_gaussian_omega_integral (m : ℕ) (hm : 0 < m) :
    (1 / Real.pi) *
        ((Real.pi * (m.totient : ℝ) / (m : ℝ)) *
            (Real.sqrt (Real.pi / (2 * Real.pi / (m : ℝ))) / 2) +
          2 * Real.sqrt 2 *
            ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2)) =
      (m.totient : ℝ) / (2 * Real.sqrt (2 * (m : ℝ))) +
        (2 * Real.sqrt 2 / Real.pi) *
          ∑ j ∈ Finset.range m, gIntegral m ((j : ℝ) + 1 / 2) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hrad : Real.pi / (2 * Real.pi / (m : ℝ)) = (m : ℝ) / 2 := by
    field_simp
    <;> ring
  have hroot : Real.sqrt (Real.pi / (2 * Real.pi / (m : ℝ))) =
      Real.sqrt ((m : ℝ) / 2) := by rw [hrad]
  have hroot' : Real.sqrt ((m : ℝ) / 2) =
      (m : ℝ) / Real.sqrt (2 * (m : ℝ)) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp [ne_of_gt hmR]
    rw [Real.sq_sqrt (by positivity)]
    <;> ring
  rw [hroot, hroot']
  field_simp [hpi, ne_of_gt hmR]
  <;> ring

end DirichletHeat.C0.UniformC0Integral
