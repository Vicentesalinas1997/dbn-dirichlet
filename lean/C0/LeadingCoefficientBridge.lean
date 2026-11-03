import C0.Proposition48Complete
import C0.Lemma47AnalyticExtension

/-!
# From the manuscript's saddle parameter to the contour definition of `C₀`

This file proves the change of variables used after the constant Taylor
coefficient `P₀ = 1` in Lemma 4.7. In particular, `leadingC0` is connected to
the original `v`-parameter integral rather than being identified with that
integral by definition.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DirichletHeat.C0.LeadingCoefficientBridge

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.Proposition48Complete
open DirichletHeat.C0.Lemma47AnalyticExtension
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.ResonantContinuation

/-- The line parameter for the contour `v = ip/m + exp(3πi/4)t` in the proof
of the Riemann--Siegel expansion. -/
def vSaddleParam (m : ℕ) (p t : ℝ) : ℂ :=
  Complex.I * (p : ℂ) / (m : ℂ) + Complex.I * lineDirection * (t : ℂ)

/-- The integrand in the manuscript's `v`-parameter formula for the constant
coefficient, after setting `P₀=1`. -/
def manuscriptC0VIntegrand (m N : ℕ) (W : ℂ → ℂ) (p t : ℝ) : ℂ :=
  let v := vSaddleParam m p t
  Complex.exp (-(Real.pi : ℂ) * Complex.I /
      (2 * (m : ℂ)) * ((m : ℂ) * v - Complex.I * (p : ℂ)) ^ 2) *
    W ((N : ℂ) + (m : ℂ) / 2 +
      Complex.I * (m : ℂ) * v / 2)

/-- The saddle variable at which the Taylor coefficient `P₀` is evaluated in
the coefficient integral of the manuscript. -/
def manuscriptTaylorArgument (m : ℕ) (p t : ℝ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) *
    ((m : ℂ) * vSaddleParam m p t - Complex.I * (p : ℂ))

/-- The integrand before inserting the value of `P₀`; its first factor is the
constant Taylor coefficient from Lemma 4.7. -/
def manuscriptC0VIntegrandWithP0
    (m N : ℕ) (W : ℂ → ℂ) (P0 : ℂ → ℂ) (p t : ℝ) : ℂ :=
  P0 (manuscriptTaylorArgument m p t) * manuscriptC0VIntegrand m N W p t

/-- `C₀` as it occurs in the original saddle-point parameter `v`; the factor
`exp(3πi/4)` is the differential of that line parameterization. -/
def manuscriptC0FromV (m N : ℕ) (W : ℂ → ℂ) (p : ℝ) : ℂ :=
  ((m : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) /
      (4 * (Real.pi : ℂ))) *
    (Complex.I * lineDirection) *
    ∫ t : ℝ, manuscriptC0VIntegrand m N W p t

/-- The coefficient integral with the manuscript's `P₀(z)` still displayed. -/
def manuscriptC0FromVWithP0
    (m N : ℕ) (W : ℂ → ℂ) (P0 : ℂ → ℂ) (p : ℝ) : ℂ :=
  ((m : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) /
      (4 * (Real.pi : ℂ))) *
    (Complex.I * lineDirection) *
    ∫ t : ℝ, manuscriptC0VIntegrandWithP0 m N W P0 p t

/-- Select one Taylor series supplied by the analytic-extension theorem and
record its constant coefficient as the manuscript's `P₀(z)`. -/
noncomputable def regularizedGConstantCoeff
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) : ℂ :=
  (Classical.choose (regularizedG_hasFPowerSeriesAt_zero m hm σ z)).coeff 0

/-- Every chosen local Taylor series has constant coefficient one. -/
theorem regularizedGConstantCoeff_eq_one
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    regularizedGConstantCoeff m hm σ z = 1 := by
  exact (Classical.choose_spec
    (regularizedG_hasFPowerSeriesAt_zero m hm σ z)).2

/-- Inserting the actual Taylor coefficient `P₀` into the `v`-integral
reduces to the displayed integrand in which it has been replaced by one. -/
theorem manuscriptC0FromVWithP0_eq_fromV
    (m N : ℕ) (hm : 0 < m) (W : ℂ → ℂ) (σ p : ℝ) :
    manuscriptC0FromVWithP0 m N W (regularizedGConstantCoeff m hm
      (σ : ℂ)) p = manuscriptC0FromV m N W p := by
  unfold manuscriptC0FromVWithP0 manuscriptC0FromV
  have hintegral :
      (∫ t : ℝ, manuscriptC0VIntegrandWithP0 m N W
        (regularizedGConstantCoeff m hm (σ : ℂ)) p t) =
        ∫ t : ℝ, manuscriptC0VIntegrand m N W p t := by
    apply integral_congr_ae
    filter_upwards with t
    simp [manuscriptC0VIntegrandWithP0,
      regularizedGConstantCoeff_eq_one m hm (σ : ℂ)]
  rw [hintegral]

private theorem vSaddleParam_x_identity
    (m N : ℕ) (hm : 0 < m) (p t : ℝ) :
    (N : ℂ) + (m : ℂ) / 2 +
        Complex.I * (m : ℂ) * vSaddleParam m p t / 2 =
      saddleDelta m N p + lineDirection * (-(m : ℝ) / 2 * t : ℝ) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold vSaddleParam saddleDelta
  push_cast
  field_simp [hmC]
  rw [Complex.I_sq]
  ring_nf

private theorem vSaddleParam_gaussian_identity
    (m : ℕ) (hm : 0 < m) (p t : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I /
        (2 * (m : ℂ)) *
          ((m : ℂ) * vSaddleParam m p t - Complex.I * (p : ℂ)) ^ 2) =
      lineGaussian m (-(m : ℝ) / 2 * t) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hinner :
      (m : ℂ) * vSaddleParam m p t - Complex.I * (p : ℂ) =
        Complex.I * (m : ℂ) * lineDirection * (t : ℂ) := by
    unfold vSaddleParam
    field_simp [hmC]
    ring
  have harg : -(Real.pi : ℂ) * Complex.I /
        (2 * (m : ℂ)) *
          ((m : ℂ) * vSaddleParam m p t - Complex.I * (p : ℂ)) ^ 2 =
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
        (lineDirection * (-(m : ℝ) / 2 * t : ℝ)) ^ 2 := by
    rw [hinner]
    have hleft :
        (Complex.I * (m : ℂ) * lineDirection * (t : ℂ)) ^ 2 =
          Complex.I ^ 2 * (m : ℂ) ^ 2 * lineDirection ^ 2 * (t : ℂ) ^ 2 := by
      ring
    have hright :
        (lineDirection * (-(m : ℝ) / 2 * t : ℝ)) ^ 2 =
          lineDirection ^ 2 * ((-(m : ℝ) / 2 * t : ℝ) : ℂ) ^ 2 := by
      push_cast
      ring
    rw [hleft, hright, lineDirection_sq, Complex.I_sq]
    push_cast
    field_simp [hmC]
  unfold lineGaussian
  rw [harg]

/-- Pointwise, the manuscript's Gaussian and cotangent-kernel argument in
the `v` variable is the same integrand as the `x`-contour parameterized by
`u = -mt/2`. -/
theorem manuscriptC0VIntegrand_eq_line
    (m N : ℕ) (hm : 0 < m) (W : ℂ → ℂ) (p t : ℝ) :
    manuscriptC0VIntegrand m N W p t =
      lineGaussian m (-(m : ℝ) / 2 * t) *
        W (saddleDelta m N p +
          lineDirection * (-(m : ℝ) / 2 * t : ℝ)) := by
  rw [manuscriptC0VIntegrand, vSaddleParam_gaussian_identity m hm,
    vSaddleParam_x_identity m N hm]

/-- The coefficient obtained from the original `v`-integral equals the
oriented contour integral used in Proposition 4.8. The only condition is the
positive conductor; the real-line substitution is proved here. -/
theorem manuscriptC0FromV_eq_leadingC0
    (m N : ℕ) (hm : 0 < m) (W : ℂ → ℂ) (p : ℝ) :
    manuscriptC0FromV m N W p = leadingC0 m N W p := by
  let f : ℝ → ℂ := fun u =>
    lineGaussian m u * W (saddleDelta m N p + lineDirection * (u : ℂ))
  let c : ℝ := -(m : ℝ) / 2
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hc : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (neg_ne_zero.mpr hmR.ne') (by norm_num)
  have hcabs : |c⁻¹| = 2 / (m : ℝ) := by
    rw [abs_inv, abs_of_neg (by dsimp [c]; linarith)]
    dsimp [c]
    field_simp [hmR.ne']
  have hcomp : ∀ t : ℝ,
      manuscriptC0VIntegrand m N W p t = f (c * t) := by
    intro t
    rw [manuscriptC0VIntegrand_eq_line m N hm W p t]
  have hchange := Measure.integral_comp_mul_left (fun u : ℝ => f u) c
  have hintegral :
      (∫ t : ℝ, manuscriptC0VIntegrand m N W p t) =
        (2 / (m : ℝ) : ℝ) • ∫ u : ℝ, f u := by
    calc
      _ = ∫ t : ℝ, f (c * t) := by
        apply integral_congr_ae
        filter_upwards with t
        exact hcomp t
      _ = |c⁻¹| • ∫ u : ℝ, f u := hchange
      _ = (2 / (m : ℝ) : ℝ) • ∫ u : ℝ, f u := by rw [hcabs]
  have hfactor :
      ((m : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) /
          (4 * (Real.pi : ℂ))) * (Complex.I * lineDirection) *
          ((2 / (m : ℝ) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (-(lineDirection / (2 * (Real.pi : ℂ) * Complex.I))) := by
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hmC, hpi]
    rw [Complex.I_sq]
    ring
  unfold manuscriptC0FromV leadingC0 contourJ
  dsimp only [f] at hintegral ⊢
  rw [hintegral]
  rw [Complex.real_smul]
  rw [← mul_assoc, hfactor]
  ring

/-- Proposition 4.8 in the manuscript's original `v`-parameter notation,
including the removable resonant case. The proof first derives the contour
normalization by change of variables, then applies the already proved branch
formula. -/
theorem manuscriptC0_v_formula_closedFormula_or_resonant
    (m M N : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (σ : ℝ) (p : ℝ)
    (hδ₀ : (M : ℝ) < saddleDeltaReal m N p)
    (hδ₁ : saddleDeltaReal m N p < (M : ℝ) + 1) :
    (if contourBranchPhase m (saddleDelta m N p) = 1 then
      manuscriptC0FromVWithP0 m N
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (regularizedGConstantCoeff m hm (σ : ℂ)) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (deriv (closedNumeratorExt m M χ) (saddleDelta m N p) /
            (4 * (Real.pi : ℂ) * Complex.I))
    else
      manuscriptC0FromVWithP0 m N
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (regularizedGConstantCoeff m hm (σ : ℂ)) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          ((incompleteResidueSum m M χ (saddleDeltaReal m N p) -
            contourBranchPhase m (saddleDelta m N p) *
              gaussianFourierK m (fun n => χ (n : ZMod m))
                (saddleDeltaReal m N p)) /
            (1 - contourBranchPhase m (saddleDelta m N p)))) := by
  have hP0 := manuscriptC0FromVWithP0_eq_fromV m N hm
    (cotangentKernel m (fun n => χ (n : ZMod m))) σ p
  rw [manuscriptC0FromV_eq_leadingC0 m N hm
    (cotangentKernel m (fun n => χ (n : ZMod m))) p] at hP0
  rw [hP0]
  exact leadingC0_closedFormula_or_resonant_at_saddle
    m M N hm χ p hδ₀ hδ₁

/-- The local expansion in Lemma 4.7 has constant coefficient `P₀=1`.
The integral identity is proved separately by `manuscriptC0FromV_eq_leadingC0`. -/
theorem manuscriptC0_normalization_from_Lemma47
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    (∃ q : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesAt
        (fun τ : ℂ =>
          DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z) q 0 ∧
        q.coeff 0 = 1) :=
  regularizedG_hasFPowerSeriesAt_zero m hm σ z

#print axioms manuscriptC0VIntegrand_eq_line
#print axioms manuscriptC0FromV_eq_leadingC0
#print axioms regularizedGConstantCoeff_eq_one
#print axioms manuscriptC0FromVWithP0_eq_fromV
#print axioms manuscriptC0_v_formula_closedFormula_or_resonant
#print axioms manuscriptC0_normalization_from_Lemma47

end DirichletHeat.C0.LeadingCoefficientBridge

end
