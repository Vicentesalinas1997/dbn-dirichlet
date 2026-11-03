import C0.BranchContinuity
import C0.UnitBranchJump

/-!
# Proposition 4.8 and Remark 4.1, with all branch cases

This module packages the separately proved nonresonant formula, resonant
continuation, and lateral branch jump. The main statements require only the
conductor and branch conditions appearing in the mathematics; resonance is
handled by a case split rather than an extra user-supplied hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.Proposition48Complete

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.FiniteContourIdentity
open DirichletHeat.C0.ResonantContinuation
open DirichletHeat.C0.BranchContinuity

/-- The real saddle parameter in the manuscript, written without an
additional variable for its complex coercion. -/
def saddleDeltaReal (m N : ℕ) (p : ℝ) : ℝ :=
  (N : ℝ) + ((m : ℝ) - p) / 2

theorem saddleDeltaReal_coe (m N : ℕ) (p : ℝ) :
    (saddleDeltaReal m N p : ℂ) = saddleDelta m N p := by
  simp [saddleDeltaReal, saddleDelta]

/-- Proposition 4.8 together with its resonant continuation, for every point
inside a fixed branch. The nonresonant case is the quotient formula; at a
resonance the value is the quotient of derivatives. No nonresonance
condition is supplied as a hypothesis. -/
theorem contourJ_closedFormula_or_resonant
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    (if contourBranchPhase m (δ : ℂ) = 1 then
      contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
        deriv (closedNumeratorExt m M χ) (δ : ℂ) /
          (4 * (Real.pi : ℂ) * Complex.I)
    else
      contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
        (incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
          gaussianFourierK m (fun n => χ (n : ZMod m)) δ) /
          (1 - contourBranchPhase m (δ : ℂ))) := by
  by_cases hρ : contourBranchPhase m (δ : ℂ) = 1
  · simpa [hρ] using contourJ_eq_resonant_derivative_quotient
      m M hm χ δ hδ₀ hδ₁ hρ
  · simpa [hρ] using proposition48_closed_formula_of_branch
      m M hm χ δ hδ₀ hδ₁ hρ

/-- The same complete case distinction for the leading coefficient, with the
normalization from Lemma 4.7 and the manuscript's `p` parameter. -/
theorem leadingC0_closedFormula_or_resonant
    (m M N : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (p δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hδparam : (δ : ℂ) = saddleDelta m N p) :
    (if contourBranchPhase m (δ : ℂ) = 1 then
      leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (deriv (closedNumeratorExt m M χ) (δ : ℂ) /
            (4 * (Real.pi : ℂ) * Complex.I))
    else
      leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          ((incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
            gaussianFourierK m (fun n => χ (n : ZMod m)) δ) /
            (1 - contourBranchPhase m (δ : ℂ)))) := by
  by_cases hρ : contourBranchPhase m (δ : ℂ) = 1
  · simpa [hρ] using leadingC0_eq_resonant_derivative_quotient
      m N M hm χ p δ hδ₀ hδ₁ hδparam.symm hρ
  · simpa [hρ] using leadingC0_closed_formula_of_branch
      m M N hm χ p δ hδ₀ hδ₁ hδparam hρ

/-- The same formula with the saddle substituted from its definition. This
version removes the auxiliary equality relating `δ` to the `p`-parameter:
the only hypotheses are the positive conductor and that the saddle lies
inside the fixed branch. -/
theorem leadingC0_closedFormula_or_resonant_at_saddle
    (m M N : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (p : ℝ)
    (hδ₀ : (M : ℝ) < saddleDeltaReal m N p)
    (hδ₁ : saddleDeltaReal m N p < (M : ℝ) + 1) :
    (if contourBranchPhase m (saddleDelta m N p) = 1 then
      leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (deriv (closedNumeratorExt m M χ) (saddleDelta m N p) /
            (4 * (Real.pi : ℂ) * Complex.I))
    else
      leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          ((incompleteResidueSum m M χ (saddleDeltaReal m N p) -
            contourBranchPhase m (saddleDelta m N p) *
              gaussianFourierK m (fun n => χ (n : ZMod m))
                (saddleDeltaReal m N p)) /
            (1 - contourBranchPhase m (saddleDelta m N p)))) := by
  have hparam : ((saddleDeltaReal m N p : ℝ) : ℂ) = saddleDelta m N p :=
    saddleDeltaReal_coe m N p
  simpa [hparam] using leadingC0_closedFormula_or_resonant
    m M N hm χ p (saddleDeltaReal m N p) hδ₀ hδ₁ hparam

/-- The translated leading coefficient in Remark 4.1 for a genuine
Dirichlet character. Periodicity is derived from the character structure, so
it is not an additional hypothesis of this concrete statement. -/
theorem dirichlet_leadingC0_translation
    (m k : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (p : ℝ) :
    leadingC0 m (m * k) (cotangentKernel m
        (fun n => χ (n : ZMod m))) p =
      (-1 : ℂ) ^ (m * k) * leadingC0 m 0
        (cotangentKernel m (fun n => χ (n : ZMod m))) p :=
  dirichlet_leadingC0_shift_multiple m k hm χ p

#print axioms contourJ_closedFormula_or_resonant
#print axioms leadingC0_closedFormula_or_resonant
#print axioms leadingC0_closedFormula_or_resonant_at_saddle
#print axioms dirichlet_leadingC0_translation

end DirichletHeat.C0.Proposition48Complete

end
