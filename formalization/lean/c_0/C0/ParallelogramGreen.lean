import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# Boundary cancellation on a rectangle of parameters

This is the real-variable Green identity used to treat the parallelogram
between two translated saddle lines.  The theorem itself has no complex
analysis assumptions: later, the pullback of a holomorphic integrand will
supply the vanishing divergence.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace DirichletHeat.C0.ParallelogramGreen

/-- Green's identity on a rectangle, in the form needed for a parameterized
parallelogram.  If the divergence vanishes on the rectangle, the oriented
boundary integral of the two component fields is zero. -/
theorem rectangle_boundary_integral_eq_zero
    (f g : ℝ × ℝ → ℂ) (f' g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ)
    (a b c d : ℝ)
    (hfc : ContinuousOn f (uIcc a b ×ˢ uIcc c d))
    (hgc : ContinuousOn g (uIcc a b ×ˢ uIcc c d))
    (hfd : ∀ x ∈ Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d),
      HasFDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d),
      HasFDerivAt g (g' x) x)
    (hdiv : ∀ x ∈ uIcc a b ×ˢ uIcc c d,
      f' x (1, 0) + g' x (0, 1) = 0) :
    ((∫ x : ℝ in a..b, g (x, d)) - ∫ x : ℝ in a..b, g (x, c)) +
      (∫ y : ℝ in c..d, f (b, y)) - ∫ y : ℝ in c..d, f (a, y) = 0 := by
  have hrect : MeasurableSet (uIcc a b ×ˢ uIcc c d) :=
    measurableSet_uIcc.prod measurableSet_uIcc
  have hzero : EqOn (fun x => f' x (1, 0) + g' x (0, 1)) (fun _ => (0 : ℂ))
      (uIcc a b ×ˢ uIcc c d) := by
    intro x hx
    exact hdiv x hx
  have hi : IntegrableOn
      (fun x => f' x (1, 0) + g' x (0, 1))
      (uIcc a b ×ˢ uIcc c d) :=
    integrableOn_zero.congr_fun hzero.symm hrect
  have hgreen := integral2_divergence_prod_of_hasFDerivAt_off_countable
    f g f' g' a c b d ∅ countable_empty hfc hgc
    (by simpa using hfd) (by simpa using hgd) hi
  have hinner : (∫ x : ℝ in a..b, ∫ y : ℝ in c..d,
      f' (x, y) (1, 0) + g' (x, y) (0, 1)) = 0 := by
    calc
      _ = ∫ x : ℝ in a..b, (0 : ℂ) := by
        apply intervalIntegral.integral_congr_ae
        apply (ae_restrict_iff' measurableSet_uIoc).1
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
        calc
          (∫ y : ℝ in c..d,
              f' (x, y) (1, 0) + g' (x, y) (0, 1)) =
              ∫ y : ℝ in c..d, (0 : ℂ) := by
            apply intervalIntegral.integral_congr_ae
            apply (ae_restrict_iff' measurableSet_uIoc).1
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
            have hy' : y ∈ uIcc c d := uIoc_subset_uIcc hy
            simp [hdiv (x, y) ⟨hx', hy'⟩]
          _ = 0 := intervalIntegral.integral_zero
      _ = 0 := intervalIntegral.integral_zero
  rw [hinner] at hgreen
  exact hgreen.symm

#print axioms rectangle_boundary_integral_eq_zero

end DirichletHeat.C0.ParallelogramGreen

end
