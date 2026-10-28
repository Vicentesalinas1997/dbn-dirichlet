import C0.FiniteResidueBoundary
import C0.ContourTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Finite contour identity for the Gaussian-weighted kernel

This file combines Cauchy's theorem for the patched remainder with the
explicit boundary integral of the crossed principal parts. The result is an
exact identity on each nonresonant branch and at every finite truncation
radius.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open scoped Interval

namespace DirichletHeat.C0.FiniteContourIdentity

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ParallelogramCauchy
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.FiniteResidueShift
open DirichletHeat.C0.FiniteResidueBoundary
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.CotangentKernelShift

/-- Oriented boundary integral of a function on the saddle parallelogram. -/
def finiteBoundary (m : ℕ) (δ R : ℝ) (F : ℂ → ℂ) : ℂ :=
  ((∫ u : ℝ in -R..R, pG m δ F (u, 1)) -
      ∫ u : ℝ in -R..R, pG m δ F (u, 0)) +
    (∫ θ : ℝ in 0..1, pF m δ F (R, θ)) -
      ∫ θ : ℝ in 0..1, pF m δ F (-R, θ)

/-- The boundary integral of the actual Gaussian-weighted cotangent kernel. -/
def weightedKernelBoundary (m _M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ R : ℝ) : ℂ :=
  finiteBoundary m δ R (weightedKernel m χ δ)

private theorem patched_top_intervalIntegrable
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (patchedRemainder m M χ δ) (u, 1))
      volume (-R) R := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  have hdiff := patchedRemainder_differentiableAt_on_parallelogram
    m M hm χ δ u 1 hδ₀ hδ₁ (by norm_num) (by norm_num)
  have hcurve : ContinuousAt (fun v : ℝ => (v, (1 : ℝ))) u := by fun_prop
  have hmap : ContinuousAt (pMap m δ) (u, 1) :=
    (map_hasF m δ (u, 1)).continuousAt
  have hmapLine : ContinuousAt (fun v : ℝ => pMap m δ (v, 1)) u :=
    ContinuousAt.comp' hmap hcurve
  have hline : ContinuousAt
      (fun v : ℝ => patchedRemainder m M χ δ (pMap m δ (v, 1))) u :=
    ContinuousAt.comp' hdiff.continuousAt hmapLine
  have hmul : ContinuousAt
      (fun v : ℝ => -lineDirection * patchedRemainder m M χ δ
        (pMap m δ (v, 1))) u := continuousAt_const.mul hline
  exact hmul.continuousWithinAt

private theorem patched_bottom_intervalIntegrable
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (patchedRemainder m M χ δ) (u, 0))
      volume (-R) R := by
  apply ContinuousOn.intervalIntegrable
  intro u hu
  have hdiff := patchedRemainder_differentiableAt_on_parallelogram
    m M hm χ δ u 0 hδ₀ hδ₁ (by norm_num) (by norm_num)
  have hcurve : ContinuousAt (fun v : ℝ => (v, (0 : ℝ))) u := by fun_prop
  have hmap : ContinuousAt (pMap m δ) (u, 0) :=
    (map_hasF m δ (u, 0)).continuousAt
  have hmapLine : ContinuousAt (fun v : ℝ => pMap m δ (v, 0)) u :=
    ContinuousAt.comp' hmap hcurve
  have hline : ContinuousAt
      (fun v : ℝ => patchedRemainder m M χ δ (pMap m δ (v, 0))) u :=
    ContinuousAt.comp' hdiff.continuousAt hmapLine
  have hmul : ContinuousAt
      (fun v : ℝ => -lineDirection * patchedRemainder m M χ δ
        (pMap m δ (v, 0))) u := continuousAt_const.mul hline
  exact hmul.continuousWithinAt

private theorem patched_right_intervalIntegrable
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (patchedRemainder m M χ δ) (R, θ))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro θ hθ
  have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa using hθ
  have hdiff := patchedRemainder_differentiableAt_on_parallelogram
    m M hm χ δ R θ hδ₀ hδ₁ hθ'.1 hθ'.2
  have hcurve : ContinuousAt (fun v : ℝ => ((R : ℝ), v)) θ := by fun_prop
  have hmap : ContinuousAt (pMap m δ) (R, θ) :=
    (map_hasF m δ (R, θ)).continuousAt
  have hmapLine : ContinuousAt (fun v : ℝ => pMap m δ (R, v)) θ :=
    ContinuousAt.comp' hmap hcurve
  have hline : ContinuousAt
      (fun v : ℝ => patchedRemainder m M χ δ (pMap m δ (R, v))) θ :=
    ContinuousAt.comp' hdiff.continuousAt hmapLine
  have hmul : ContinuousAt
      (fun v : ℝ => (m : ℂ) * patchedRemainder m M χ δ
        (pMap m δ (R, v))) θ := continuousAt_const.mul hline
  exact hmul.continuousWithinAt

private theorem patched_left_intervalIntegrable
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (patchedRemainder m M χ δ) (-R, θ))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro θ hθ
  have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa using hθ
  have hdiff := patchedRemainder_differentiableAt_on_parallelogram
    m M hm χ δ (-R) θ hδ₀ hδ₁ hθ'.1 hθ'.2
  have hcurve : ContinuousAt (fun v : ℝ => ((-R : ℝ), v)) θ := by fun_prop
  have hmap : ContinuousAt (pMap m δ) (-R, θ) :=
    (map_hasF m δ (-R, θ)).continuousAt
  have hmapLine : ContinuousAt (fun v : ℝ => pMap m δ (-R, v)) θ :=
    ContinuousAt.comp' hmap hcurve
  have hline : ContinuousAt
      (fun v : ℝ => patchedRemainder m M χ δ (pMap m δ (-R, v))) θ :=
    ContinuousAt.comp' hdiff.continuousAt hmapLine
  have hmul : ContinuousAt
      (fun v : ℝ => (m : ℂ) * patchedRemainder m M χ δ
        (pMap m δ (-R, v))) θ := continuousAt_const.mul hline
  exact hmul.continuousWithinAt

private theorem principal_top_intervalIntegrable
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 1))
      volume (-R) R := by
  classical
  let S := crossedPoles m M
  have hterms : ∀ n ∈ S, IntervalIntegrable
      (fun u : ℝ => pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ)))
        (u, 1)) volume (-R) R := by
    intro n hn
    exact top_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn
  have hsum := IntervalIntegrable.sum S hterms
  have hfun : (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 1)) =
      fun u => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1) := by
    funext u
    simp [pG, pMap, principalPart, S, Finset.mul_sum]
  rw [hfun]
  have heq : (∑ n ∈ S, fun u : ℝ => pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1)) =
      fun u : ℝ => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1) := by
    funext u
    simp
  rw [← heq]
  exact hsum

private theorem principal_bottom_intervalIntegrable
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 0))
      volume (-R) R := by
  classical
  let S := crossedPoles m M
  have hterms : ∀ n ∈ S, IntervalIntegrable
      (fun u : ℝ => pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ)))
        (u, 0)) volume (-R) R := by
    intro n hn
    exact bottom_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn
  have hsum := IntervalIntegrable.sum S hterms
  have hfun : (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 0)) =
      fun u => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0) := by
    funext u
    simp [pG, pMap, principalPart, S, Finset.mul_sum]
  rw [hfun]
  have heq : (∑ n ∈ S, fun u : ℝ => pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0)) =
      fun u : ℝ => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0) := by
    funext u
    simp
  rw [← heq]
  exact hsum

private theorem principal_right_intervalIntegrable
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) (hR : 0 < R) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (principalPart m M χ δ) (R, θ))
      volume 0 1 := by
  classical
  let S := crossedPoles m M
  have hterms : ∀ n ∈ S, IntervalIntegrable
      (fun θ : ℝ => pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ)))
        (R, θ)) volume 0 1 := by
    intro n hn
    exact right_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn hR
  have hsum := IntervalIntegrable.sum S hterms
  have hfun : (fun θ : ℝ => pF m δ (principalPart m M χ δ) (R, θ)) =
      fun θ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ) := by
    funext θ
    simp [pF, pMap, principalPart, S, Finset.mul_sum]
  rw [hfun]
  have heq : (∑ n ∈ S, fun θ : ℝ => pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ)) =
      fun θ : ℝ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ) := by
    funext θ
    simp
  rw [← heq]
  exact hsum

private theorem principal_left_intervalIntegrable
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) (hR : 0 < R) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (principalPart m M χ δ) (-R, θ))
      volume 0 1 := by
  classical
  let S := crossedPoles m M
  have hterms : ∀ n ∈ S, IntervalIntegrable
      (fun θ : ℝ => pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ)))
        (-R, θ)) volume 0 1 := by
    intro n hn
    exact left_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn hR
  have hsum := IntervalIntegrable.sum S hterms
  have hfun : (fun θ : ℝ => pF m δ (principalPart m M χ δ) (-R, θ)) =
      fun θ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ) := by
    funext θ
    simp [pF, pMap, principalPart, S, Finset.mul_sum]
  rw [hfun]
  have heq : (∑ n ∈ S, fun θ : ℝ => pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ)) =
      fun θ : ℝ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ) := by
    funext θ
    simp
  rw [← heq]
  exact hsum

private theorem boundary_add
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hR : 0 < R) :
    finiteBoundary m δ R (weightedKernel m χ δ) =
      finiteBoundary m δ R (patchedRemainder m M χ δ) +
        finiteBoundary m δ R (principalPart m M χ δ) := by
  have hpt : IntervalIntegrable
      (fun u : ℝ => pG m δ (patchedRemainder m M χ δ) (u, 1)) volume (-R) R :=
    patched_top_intervalIntegrable m M hm χ δ R hδ₀ hδ₁
  have hpb : IntervalIntegrable
      (fun u : ℝ => pG m δ (patchedRemainder m M χ δ) (u, 0)) volume (-R) R :=
    patched_bottom_intervalIntegrable m M hm χ δ R hδ₀ hδ₁
  have hpr : IntervalIntegrable
      (fun θ : ℝ => pF m δ (patchedRemainder m M χ δ) (R, θ)) volume 0 1 :=
    patched_right_intervalIntegrable m M hm χ δ R hδ₀ hδ₁
  have hpl : IntervalIntegrable
      (fun θ : ℝ => pF m δ (patchedRemainder m M χ δ) (-R, θ)) volume 0 1 :=
    patched_left_intervalIntegrable m M hm χ δ R hδ₀ hδ₁
  have hst : IntervalIntegrable
      (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 1)) volume (-R) R :=
    principal_top_intervalIntegrable m M χ δ R hδ₀ hδ₁
  have hsb : IntervalIntegrable
      (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 0)) volume (-R) R :=
    principal_bottom_intervalIntegrable m M χ δ R hδ₀ hδ₁
  have hsr : IntervalIntegrable
      (fun θ : ℝ => pF m δ (principalPart m M χ δ) (R, θ)) volume 0 1 :=
    principal_right_intervalIntegrable m M χ δ R hδ₀ hδ₁ hR
  have hsl : IntervalIntegrable
      (fun θ : ℝ => pF m δ (principalPart m M χ δ) (-R, θ)) volume 0 1 :=
    principal_left_intervalIntegrable m M χ δ R hδ₀ hδ₁ hR
  have htop : (∫ u : ℝ in -R..R,
      pG m δ (weightedKernel m χ δ) (u, 1)) =
      (∫ u : ℝ in -R..R, pG m δ (patchedRemainder m M χ δ) (u, 1)) +
        ∫ u : ℝ in -R..R, pG m δ (principalPart m M χ δ) (u, 1) := by
    rw [← intervalIntegral.integral_add hpt hst]
    apply intervalIntegral.integral_congr
    intro u hu
    have heq := patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R u 1 hδ₀ hδ₁ hR (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr rfl)))
    have hdecomp : weightedKernel m χ δ (pMap m δ (u, 1)) =
        patchedRemainder m M χ δ (pMap m δ (u, 1)) +
          principalPart m M χ δ (pMap m δ (u, 1)) := by
      rw [heq]
      simp [unpatchedRemainder]
    change -lineDirection * weightedKernel m χ δ
        (pMap m δ (u, 1)) = _
    rw [hdecomp]
    simp only [pG]
    ring
  have hbottom : (∫ u : ℝ in -R..R,
      pG m δ (weightedKernel m χ δ) (u, 0)) =
      (∫ u : ℝ in -R..R, pG m δ (patchedRemainder m M χ δ) (u, 0)) +
        ∫ u : ℝ in -R..R, pG m δ (principalPart m M χ δ) (u, 0) := by
    rw [← intervalIntegral.integral_add hpb hsb]
    apply intervalIntegral.integral_congr
    intro u hu
    have heq := patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R u 0 hδ₀ hδ₁ hR (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inl rfl)))
    have hdecomp : weightedKernel m χ δ (pMap m δ (u, 0)) =
        patchedRemainder m M χ δ (pMap m δ (u, 0)) +
          principalPart m M χ δ (pMap m δ (u, 0)) := by
      rw [heq]
      simp [unpatchedRemainder]
    change -lineDirection * weightedKernel m χ δ
        (pMap m δ (u, 0)) = _
    rw [hdecomp]
    simp only [pG]
    ring
  have hright : (∫ θ : ℝ in 0..1,
      pF m δ (weightedKernel m χ δ) (R, θ)) =
      (∫ θ : ℝ in 0..1, pF m δ (patchedRemainder m M χ δ) (R, θ)) +
        ∫ θ : ℝ in 0..1, pF m δ (principalPart m M χ δ) (R, θ) := by
    rw [← intervalIntegral.integral_add hpr hsr]
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa using hθ
    have heq := patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R R θ hδ₀ hδ₁ hR hθ'.1 hθ'.2
      (Or.inr (Or.inl rfl))
    have hdecomp : weightedKernel m χ δ (pMap m δ (R, θ)) =
        patchedRemainder m M χ δ (pMap m δ (R, θ)) +
          principalPart m M χ δ (pMap m δ (R, θ)) := by
      rw [heq]
      simp [unpatchedRemainder]
    change (m : ℂ) * weightedKernel m χ δ
        (pMap m δ (R, θ)) = _
    rw [hdecomp]
    simp only [pF]
    ring
  have hleft : (∫ θ : ℝ in 0..1,
      pF m δ (weightedKernel m χ δ) (-R, θ)) =
      (∫ θ : ℝ in 0..1, pF m δ (patchedRemainder m M χ δ) (-R, θ)) +
        ∫ θ : ℝ in 0..1, pF m δ (principalPart m M χ δ) (-R, θ) := by
    rw [← intervalIntegral.integral_add hpl hsl]
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa using hθ
    have heq := patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R (-R) θ hδ₀ hδ₁ hR hθ'.1 hθ'.2
      (Or.inl rfl)
    have hdecomp : weightedKernel m χ δ (pMap m δ (-R, θ)) =
        patchedRemainder m M χ δ (pMap m δ (-R, θ)) +
          principalPart m M χ δ (pMap m δ (-R, θ)) := by
      rw [heq]
      simp [unpatchedRemainder]
    change (m : ℂ) * weightedKernel m χ δ
        (pMap m δ (-R, θ)) = _
    rw [hdecomp]
    simp only [pF]
    ring
  simp only [finiteBoundary]
  rw [htop, hbottom, hright, hleft]
  ring

/-- The actual weighted kernel has boundary integral equal to the sum of
the crossed residues. No residue theorem is assumed: the remainder is
regularized, Cauchy's theorem is applied to it, and the principal parts are
integrated explicitly. -/
theorem weightedKernelBoundary_eq_residueSum
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ R : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hR : 0 < R) :
    weightedKernelBoundary m M χ δ R =
      -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ := by
  rw [weightedKernelBoundary, boundary_add m M hm χ δ R hδ₀ hδ₁ hR]
  have hpatch : finiteBoundary m δ R (patchedRemainder m M χ δ) = 0 := by
    simpa [finiteBoundary] using
      patchedRemainder_parallelogramBoundary_eq_zero
        m M hm χ δ R hδ₀ hδ₁
  rw [hpatch, zero_add]
  simpa [finiteBoundary, principalPartBoundary] using
    principalPartBoundary_eq_residueSum m M χ δ R hδ₀ hδ₁ hR

private theorem pMap_top_eq_shiftedLine (m : ℕ) (δ u : ℝ) :
    pMap m δ (u, 1) = (δ : ℂ) + (m : ℂ) +
      lineDirection * (u : ℂ) := by
  simp [pMap]
  ring

private theorem pMap_bottom_eq_saddleLine (m : ℕ) (δ u : ℝ) :
    pMap m δ (u, 0) = (δ : ℂ) + lineDirection * (u : ℂ) := by
  simp [pMap]

private theorem pMap_side_eq_stripPoint (m : ℕ) (δ u θ : ℝ) :
    pMap m δ (u, θ) = ContourTail.stripPoint m δ u θ := by
  simp [pMap, ContourTail.stripPoint]
  ring

/-! The next theorem takes the finite parallelogram identity to the limit.
The two horizontal sides converge by integrability of their line kernels;
the two closing sides tend to zero by the Gaussian tail estimates. -/

/-- Moving the saddle line across the next conductor strip changes its
normalized contour integral by exactly the incomplete residue sum. This is
the contour-shift identity used in Proposition 4.8; no contour identity is
included as a hypothesis. -/
theorem shiftedContour_eq_contourJ_sub_residueSum
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    fixedGaussianShiftContour m
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (δ : ℂ) (m : ℝ) =
      contourJ m (cotangentKernel m (fun n => χ (n : ZMod m)))
          (δ : ℂ) - incompleteResidueSum m M χ δ := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  let W : ℂ → ℂ := cotangentKernel m χnat
  let top : ℝ → ℂ := fun u =>
    fixedGaussianShiftIntegrand m W (δ : ℂ) (m : ℝ) u
  let bottom : ℝ → ℂ := fun u =>
    lineGaussian m u * W ((δ : ℂ) + lineDirection * (u : ℂ))
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hbranchL : ((M : ℤ) : ℝ) < δ := by exact_mod_cast hδ₀
  have hbranchR : δ < (((M + 1 : ℤ) : ℝ)) := by exact_mod_cast hδ₁
  have hnotInt : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) :=
    real_not_integer_of_between_consecutive_ints (M : ℤ) δ hbranchL hbranchR
  have hperiod : ∀ n, χnat (n + m) = χnat n := by
    intro n
    dsimp [χnat]
    exact dirichletCharacter_nat_periodic m χ n
  have hshift : KernelShift m W := by
    exact cotangentKernel_has_shift m hm χnat hperiod
  have hbaseInt : Integrable bottom := by
    dsimp [bottom, W, χnat]
    exact cotangentKernel_line_integrand_integrable m hm
      (fun n => χ (n : ZMod m)) δ hnotInt
  have hphaseInt : Integrable (phaseLineIntegrand m W (δ : ℂ)) := by
    exact phaseLineIntegrand_integrable_of_branch m hm χnat
      (M : ℤ) δ hbranchL hbranchR
  have htopInt : Integrable top := by
    have hmul : Integrable (fun u : ℝ =>
        contourBranchPhase m (δ : ℂ) * phaseLineIntegrand m W (δ : ℂ) u) :=
      hphaseInt.const_mul (contourBranchPhase m (δ : ℂ))
    have hpoint : ∀ u : ℝ, top u =
        contourBranchPhase m (δ : ℂ) * phaseLineIntegrand m W (δ : ℂ) u := by
      intro u
      exact fixedGaussianShiftIntegrand_at_m m hm W hshift (δ : ℂ) u
    exact hmul.congr (Filter.Eventually.of_forall fun u => (hpoint u).symm)
  have htopPoint : ∀ u : ℝ,
      pG m δ (weightedKernel m χ δ) (u, 1) = -lineDirection * top u := by
    intro u
    have hmap := pMap_top_eq_shiftedLine m δ u
    have hdispl : pMap m δ (u, 1) - (δ : ℂ) =
        (m : ℂ) + lineDirection * (u : ℂ) := by
      rw [hmap]
      ring
    have hgauss : saddleGaussian m δ (pMap m δ (u, 1)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          ((m : ℂ) + lineDirection * (u : ℂ)) ^ 2) := by
      rw [saddleGaussian, hdispl]
    change -lineDirection *
        (saddleGaussian m δ (pMap m δ (u, 1)) *
          cotangentKernel m (fun n => χ (n : ZMod m))
            (pMap m δ (u, 1))) = _
    rw [hgauss, hmap]
    rfl
  have hbottomPoint : ∀ u : ℝ,
      pG m δ (weightedKernel m χ δ) (u, 0) = -lineDirection * bottom u := by
    intro u
    have hmap := pMap_bottom_eq_saddleLine m δ u
    have hdispl : pMap m δ (u, 0) - (δ : ℂ) =
        lineDirection * (u : ℂ) := by rw [hmap]; ring
    have hgauss : saddleGaussian m δ (pMap m δ (u, 0)) = lineGaussian m u := by
      rw [saddleGaussian, hdispl, lineGaussian]
    change -lineDirection *
        (saddleGaussian m δ (pMap m δ (u, 0)) *
          cotangentKernel m (fun n => χ (n : ZMod m))
            (pMap m δ (u, 0))) = _
    rw [hgauss, hmap]
  have htopEq (R : ℝ) :
      (∫ u : ℝ in -R..R, pG m δ (weightedKernel m χ δ) (u, 1)) =
        -lineDirection * (∫ u : ℝ in -R..R, top u) := by
    calc
      _ = ∫ u : ℝ in -R..R, -lineDirection * top u :=
        intervalIntegral.integral_congr fun u _ => htopPoint u
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hbottomEq (R : ℝ) :
      (∫ u : ℝ in -R..R, pG m δ (weightedKernel m χ δ) (u, 0)) =
        -lineDirection * (∫ u : ℝ in -R..R, bottom u) := by
    calc
      _ = ∫ u : ℝ in -R..R, -lineDirection * bottom u :=
        intervalIntegral.integral_congr fun u _ => hbottomPoint u
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hrightPoint (R θ : ℝ) :
      pF m δ (weightedKernel m χ δ) (R, θ) =
        ContourTail.parallelogramSideIntegrand m χnat δ R θ := by
    have hmap := pMap_side_eq_stripPoint m δ R θ
    change (m : ℂ) *
        (saddleGaussian m δ (pMap m δ (R, θ)) * W (pMap m δ (R, θ))) = _
    rw [hmap]
    dsimp [ContourTail.parallelogramSideIntegrand]
    ring
  have hleftPoint (R θ : ℝ) :
      pF m δ (weightedKernel m χ δ) (-R, θ) =
        ContourTail.parallelogramSideIntegrand m χnat δ (-R) θ := by
    have hmap := pMap_side_eq_stripPoint m δ (-R) θ
    change (m : ℂ) *
        (saddleGaussian m δ (pMap m δ (-R, θ)) * W (pMap m δ (-R, θ))) = _
    rw [hmap]
    dsimp [ContourTail.parallelogramSideIntegrand]
    ring
  have hrightEq (R : ℝ) :
      (∫ θ : ℝ in 0..1, pF m δ (weightedKernel m χ δ) (R, θ)) =
        ContourTail.parallelogramSideIntegral m χnat δ R := by
    rw [ContourTail.parallelogramSideIntegral]
    exact intervalIntegral.integral_congr fun θ _ => hrightPoint R θ
  have hleftEq (R : ℝ) :
      (∫ θ : ℝ in 0..1, pF m δ (weightedKernel m χ δ) (-R, θ)) =
        ContourTail.parallelogramSideIntegral m χnat δ (-R) := by
    rw [ContourTail.parallelogramSideIntegral]
    exact intervalIntegral.integral_congr fun θ _ => hleftPoint R θ
  have htopLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R, pG m δ (weightedKernel m χ δ) (u, 1))
      atTop (nhds (-lineDirection * ∫ u : ℝ, top u)) := by
    have h := intervalIntegral_tendsto_integral htopInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    apply hmul.congr'
    filter_upwards with R
    exact (htopEq R).symm
  have hbottomLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R, pG m δ (weightedKernel m χ δ) (u, 0))
      atTop (nhds (-lineDirection * ∫ u : ℝ, bottom u)) := by
    have h := intervalIntegral_tendsto_integral hbaseInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    apply hmul.congr'
    filter_upwards with R
    exact (hbottomEq R).symm
  have hrightLim : Tendsto
      (fun R : ℝ => ∫ θ : ℝ in 0..1,
        pF m δ (weightedKernel m χ δ) (R, θ)) atTop (nhds 0) := by
    have hEq : (fun R : ℝ => ∫ θ : ℝ in 0..1,
        pF m δ (weightedKernel m χ δ) (R, θ)) =
        fun R => ContourTail.parallelogramSideIntegral m χnat δ R := by
      funext R
      exact hrightEq R
    rw [hEq]
    exact ContourTail.parallelogramSideIntegral_tendsto_zero_atTop m hm χnat δ
  have hleftLim : Tendsto
      (fun R : ℝ => ∫ θ : ℝ in 0..1,
        pF m δ (weightedKernel m χ δ) (-R, θ)) atTop (nhds 0) := by
    have hEq : (fun R : ℝ => ∫ θ : ℝ in 0..1,
        pF m δ (weightedKernel m χ δ) (-R, θ)) =
        fun R => ContourTail.parallelogramSideIntegral m χnat δ (-R) := by
      funext R
      exact hleftEq R
    rw [hEq]
    exact ContourTail.parallelogramSideIntegral_tendsto_zero_atBot m hm χnat δ
  have hboundaryLim : Tendsto
      (fun R : ℝ => weightedKernelBoundary m M χ δ R) atTop
      (nhds ((-lineDirection * ∫ u : ℝ, top u) -
        (-lineDirection * ∫ u : ℝ, bottom u))) := by
    unfold weightedKernelBoundary finiteBoundary
    simpa using (htopLim.sub hbottomLim).add hrightLim |>.sub hleftLim
  have hboundaryConst : Tendsto
      (fun R : ℝ => weightedKernelBoundary m M χ δ R) atTop
      (nhds (-2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ)) := by
    have hcst : Tendsto (fun _ : ℝ =>
        -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ)
        atTop (nhds (-2 * (Real.pi : ℂ) * Complex.I *
          incompleteResidueSum m M χ δ)) := tendsto_const_nhds
    apply hcst.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (weightedKernelBoundary_eq_residueSum m M hm χ δ R hδ₀ hδ₁ hR).symm
  have hraw := tendsto_nhds_unique hboundaryLim hboundaryConst
  have hscaled : c *
      (fixedGaussianShiftContour m W (δ : ℂ) (m : ℝ) -
        contourJ m W (δ : ℂ)) =
      -c * incompleteResidueSum m M χ δ := by
    calc
      _ = (-lineDirection * ∫ u : ℝ, top u) -
          (-lineDirection * ∫ u : ℝ, bottom u) := by
        dsimp [c, fixedGaussianShiftContour, contourJ, top, bottom]
        field_simp [hc]
      _ = -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ := hraw
      _ = _ := by dsimp [c]; ring
  have hdiff : fixedGaussianShiftContour m W (δ : ℂ) (m : ℝ) -
      contourJ m W (δ : ℂ) = -incompleteResidueSum m M χ δ := by
    calc
      _ = c⁻¹ * (c *
          (fixedGaussianShiftContour m W (δ : ℂ) (m : ℝ) -
            contourJ m W (δ : ℂ))) := by field_simp [hc]
      _ = c⁻¹ * (-c * incompleteResidueSum m M χ δ) := by rw [hscaled]
      _ = _ := by field_simp [hc]
  linear_combination hdiff

/-- Numerator identity in Proposition 4.8, derived from the finite contour
calculation and the two line-integral evaluations. Its hypotheses are just
the conductor being positive and the saddle lying inside the stated branch. -/
theorem proposition48_numerator_identity_of_branch
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    (1 - contourBranchPhase m (δ : ℂ)) *
        contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
      incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
        gaussianFourierK m (fun n => χ (n : ZMod m)) δ := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  let W : ℂ → ℂ := cotangentKernel m χnat
  have hbranchL : ((M : ℤ) : ℝ) < δ := by exact_mod_cast hδ₀
  have hbranchR : δ < (((M + 1 : ℤ) : ℝ)) := by exact_mod_cast hδ₁
  have hperiod : ∀ n, χnat (n + m) = χnat n := by
    intro n
    dsimp [χnat]
    exact dirichletCharacter_nat_periodic m χ n
  have hshift : KernelShift m W :=
    cotangentKernel_has_shift m hm χnat hperiod
  have htranslate := shiftedContour_eq_contourJ_sub_residueSum
    m M hm χ δ hδ₀ hδ₁
  have hphaseShift := fixedGaussianShiftContour_at_m m hm W hshift (δ : ℂ)
  have hweighted := phaseLineContour_sub_contourJ_eq_negK_of_branch
    m hm χnat (M : ℤ) δ hbranchL hbranchR
  simpa [χnat, W] using closedFormula_identity_of_contour_inputs
    (contourJ m W (δ : ℂ)) (incompleteResidueSum m M χ δ)
    (gaussianFourierK m χnat δ) (contourBranchPhase m (δ : ℂ))
    (fixedGaussianShiftContour m W (δ : ℂ) (m : ℝ))
    (phaseLineContour m W (δ : ℂ)) htranslate hphaseShift hweighted

/-- The explicit quotient in Proposition 4.8 on a nonresonant branch. -/
theorem proposition48_closed_formula_of_branch
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hρ : contourBranchPhase m (δ : ℂ) ≠ 1) :
    contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
      (incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
        gaussianFourierK m (fun n => χ (n : ZMod m)) δ) /
        (1 - contourBranchPhase m (δ : ℂ)) := by
  exact closedFormula_from_contour_identities
    (contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ))
    (incompleteResidueSum m M χ δ)
    (gaussianFourierK m (fun n => χ (n : ZMod m)) δ)
    (contourBranchPhase m (δ : ℂ))
    (proposition48_numerator_identity_of_branch m M hm χ δ hδ₀ hδ₁) hρ

/-- Proposition 4.8 in the paper's `p` parametrization. The phase identity
is substituted only after proving the contour formula on its fixed branch. -/
theorem proposition48_closed_formula_in_p
    (m M : ℕ) (N : ℤ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ p : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hparam : (δ : ℂ) = (N : ℂ) + ((m : ℂ) - (p : ℂ)) / 2)
    (hρ : (-1 : ℂ) ^ m * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) ≠ 1) :
    contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
      (incompleteResidueSum m M χ δ -
        ((-1 : ℂ) ^ m * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ))) *
          gaussianFourierK m (fun n => χ (n : ZMod m)) δ) /
        (1 - (-1 : ℂ) ^ m * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ))) := by
  have hphase := contourBranchPhase_eq_p_phase m N p (δ : ℂ) hparam
  have hρ' : contourBranchPhase m (δ : ℂ) ≠ 1 := by
    rw [hphase]
    exact hρ
  rw [proposition48_closed_formula_of_branch m M hm χ δ hδ₀ hδ₁ hρ', hphase]

/-- The formula for the leading coefficient, using the normalization of
Lemma 4.7 and the fixed-branch quotient from Proposition 4.8. -/
theorem leadingC0_closed_formula_of_branch
    (m M N : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (p : ℝ)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hδparam : (δ : ℂ) = saddleDelta m N p)
    (hρ : contourBranchPhase m (δ : ℂ) ≠ 1) :
    leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
        ((incompleteResidueSum m M χ δ - contourBranchPhase m (δ : ℂ) *
          gaussianFourierK m (fun n => χ (n : ZMod m)) δ) /
          (1 - contourBranchPhase m (δ : ℂ))) := by
  rw [leadingC0, ← hδparam,
    proposition48_closed_formula_of_branch m M hm χ δ hδ₀ hδ₁ hρ]

/-- Remark 4.2 for the concrete Dirichlet cotangent kernel: translating its
saddle by `m k` multiplies the leading coefficient by `(-1)^(m k)`. -/
theorem dirichlet_leadingC0_shift_multiple
    (m k : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (p : ℝ) :
    leadingC0 m (m * k)
        (cotangentKernel m (fun n => χ (n : ZMod m))) p =
      (-1 : ℂ) ^ (m * k) * leadingC0 m 0
        (cotangentKernel m (fun n => χ (n : ZMod m))) p := by
  apply leadingC0_shift_multiple
  exact cotangentKernel_has_shift m hm
    (fun n => χ (n : ZMod m)) (dirichletCharacter_nat_periodic m χ)

/-- At resonance, the numerator in Proposition 4.8 vanishes on each fixed
branch. This is the cancellation needed before taking the analytic
continuation of the quotient. -/
theorem proposition48_resonant_numerator_eq_zero
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hρ : contourBranchPhase m (δ : ℂ) = 1) :
    incompleteResidueSum m M χ δ -
        contourBranchPhase m (δ : ℂ) *
          gaussianFourierK m (fun n => χ (n : ZMod m)) δ = 0 := by
  have h := proposition48_numerator_identity_of_branch m M hm χ δ hδ₀ hδ₁
  rw [hρ] at h
  rw [hρ]
  simpa using h.symm

/-- The numerator cancellation at resonance is equivalently the equality of
the incomplete residue sum and the Gaussian Fourier coefficient. -/
theorem proposition48_resonant_residueSum_eq_gaussianFourierK
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hρ : contourBranchPhase m (δ : ℂ) = 1) :
    incompleteResidueSum m M χ δ =
      gaussianFourierK m (fun n => χ (n : ZMod m)) δ := by
  have h := proposition48_resonant_numerator_eq_zero
    m M hm χ δ hδ₀ hδ₁ hρ
  rw [hρ] at h
  simpa using sub_eq_zero.mp h

#print axioms weightedKernelBoundary_eq_residueSum
#print axioms shiftedContour_eq_contourJ_sub_residueSum
#print axioms proposition48_numerator_identity_of_branch
#print axioms proposition48_closed_formula_of_branch
#print axioms proposition48_closed_formula_in_p
#print axioms leadingC0_closed_formula_of_branch
#print axioms dirichlet_leadingC0_shift_multiple
#print axioms proposition48_resonant_numerator_eq_zero
#print axioms proposition48_resonant_residueSum_eq_gaussianFourierK

end DirichletHeat.C0.FiniteContourIdentity

end
