import C0.FixedBranchContour
import C0.ContourGeometry
import C0.ResidueContour
import C0.FiniteResidueShift
import C0.RegularizedCotangent
import Mathlib.Tactic

/-!
# The jump at an integer branch endpoint

This module starts the residue calculation for adjacent unit-width branches.
The regularized kernel is constructed from the residue already proved in
`RegularizedCotangent`; no contour-jump identity is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open scoped Interval Topology

namespace DirichletHeat.C0.UnitBranchJump

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.VariableWidthCauchy
open DirichletHeat.C0.ContourGeometry
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.RegularizedCotangent
open DirichletHeat.C0.ResidueContour
open DirichletHeat.C0.FiniteResidueShift
open DirichletHeat.C0.FixedBranchContour
open DirichletHeat.C0.ContourTail
open DirichletHeat.C0.GaussianFourierSum

private def rawKernel (m : ℕ) (χ : DirichletCharacter ℂ m) (d : ℝ) (z : ℂ) : ℂ :=
  saddleGaussian m d z * cotangentKernel m (fun k => χ (k : ZMod m)) z

private def regularizedKernel (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (d : ℝ) (z : ℂ) : ℂ :=
  dslope
    (Function.update
      (fun w : ℂ => (w - (M : ℂ)) * rawKernel m χ d w)
      (M : ℂ) (incompleteResidueSummand m χ d M))
    (M : ℂ) z

private def poleKernel (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (d : ℝ) (z : ℂ) : ℂ :=
  incompleteResidueSummand m χ d M / (z - (M : ℂ))

/-- The oriented boundary integral of the unit-width parallelogram whose
horizontal crossings are the two half-integers around `M`. -/
private def unitBoundary (M : ℕ) (R : ℝ) (F : ℂ → ℂ) : ℂ :=
  ((∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) F (u, 1)) -
      ∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) F (u, 0)) +
    (∫ θ : ℝ in 0..1,
        vF 1 ((M : ℝ) - 1 / 2) F (R, θ)) -
      ∫ θ : ℝ in 0..1,
        vF 1 ((M : ℝ) - 1 / 2) F (-R, θ)

private theorem vMap_unit_eq_saddleParallelogram (M : ℕ) (u θ : ℝ) :
    vMap 1 ((M : ℝ) - 1 / 2) (u, θ) =
      saddleParallelogramPoint 1 ((M : ℝ) - 1 / 2) u θ := by
  simp [vMap, saddleParallelogramPoint]

/-- The unit-width strip centered at the integer `M` contains only that
integer. Its imaginary coordinate forces `u=0`, and the real coordinate
then forces `θ=1/2`. -/
private theorem integer_point_in_unit_strip
    (M : ℕ) (hM : 1 ≤ M) (q : ℤ) (u θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hz : vMap 1 ((M : ℝ) - 1 / 2) (u, θ) = (q : ℂ)) :
    u = 0 ∧ θ = 1 / 2 ∧ q = M := by
  have hδlo : ((M - 1 : ℕ) : ℝ) < (M : ℝ) - 1 / 2 := by
    have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      norm_num
    rw [hcast]
    linarith
  have hδhi : (M : ℝ) - 1 / 2 < ((M - 1 : ℕ) : ℝ) + 1 := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      norm_num
    rw [hcast]
    linarith
  have hgeom := int_point_in_saddleParallelogram 1 (M - 1) q
    ((M : ℝ) - 1 / 2) u θ (by norm_num) hδlo hδhi hθ₀ hθ₁
      (by rw [← vMap_unit_eq_saddleParallelogram]; exact hz)
  rcases hgeom with ⟨hu, hq₀, hqlo, hqhi⟩
  have hnat : q.toNat = M := by omega
  have hq : q = (M : ℤ) := by
    rw [← hnat]
    exact (Int.toNat_of_nonneg hq₀).symm
  have hreal : (M : ℝ) - 1 / 2 + θ = (q : ℝ) := by
    have h := congrArg Complex.re hz
    simpa [vMap, Complex.add_re, Complex.mul_re, hu] using h
  have hθ : θ = 1 / 2 := by
    rw [hq] at hreal
    norm_cast at hreal
    linarith
  exact ⟨hu, hθ, hq⟩

/-- No integer lies on any edge of the finite unit-width parallelogram. -/
private theorem unit_strip_boundary_no_integer
    (M : ℕ) (hM : 1 ≤ M) (R : ℝ) (hR : 0 < R)
    {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hedge : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    vMap 1 ((M : ℝ) - 1 / 2) (u, θ) ∉
      Set.range (fun q : ℤ => (q : ℂ)) := by
  intro hz
  obtain ⟨q, hq⟩ := hz
  obtain ⟨hu, hθ, _⟩ := integer_point_in_unit_strip M hM q u θ
    hθ₀ hθ₁ hq.symm
  rcases hedge with hleft | hright | hbottom | htop
  · rw [hu] at hleft
    linarith
  · rw [hu] at hright
    linarith
  · rw [hθ] at hbottom
    norm_num at hbottom
  · rw [hθ] at htop
    norm_num at htop

/-- The unregularized Gaussian-weighted kernel is differentiable on the
boundary of the finite unit-width parallelogram. -/
private theorem rawKernel_differentiableAt_boundary
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) (R : ℝ) (hR : 0 < R)
    {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hedge : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    DifferentiableAt ℂ (rawKernel m χ (M : ℝ))
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := by
  exact saddleGaussian_mul_kernel_differentiableAt_of_not_int
    m hm (fun k => χ (k : ZMod m)) (M : ℝ)
    (unit_strip_boundary_no_integer M hM R hR hθ₀ hθ₁ hedge)

private theorem horizontalBoundary_integrable
    (M : ℕ) (R θ : ℝ) (F : ℂ → ℂ)
    (hF : ∀ u : ℝ, DifferentiableAt ℂ F
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) :
    IntervalIntegrable
      (fun u : ℝ => vG 1 ((M : ℝ) - 1 / 2) F (u, θ)) volume (-R) R := by
  have hcont : Continuous (fun u : ℝ =>
      vG 1 ((M : ℝ) - 1 / 2) F (u, θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hparam : ContinuousAt
        (fun t : ℝ => vMap 1 ((M : ℝ) - 1 / 2) (t, θ)) u := by
      simp only [vMap]
      fun_prop
    have hFcont : ContinuousAt F
        (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := (hF u).continuousAt
    have hcomp : ContinuousAt
        (fun t : ℝ => F (vMap 1 ((M : ℝ) - 1 / 2) (t, θ))) u := by
      exact ContinuousAt.comp (g := F)
        (f := fun t : ℝ => vMap 1 ((M : ℝ) - 1 / 2) (t, θ))
        (x := u) hFcont hparam
    change ContinuousAt
      (fun u : ℝ => -lineDirection *
        F (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) u
    exact continuousAt_const.mul hcomp
  exact hcont.intervalIntegrable (-R) R

private theorem sideBoundary_integrable
    (M : ℕ) (R u : ℝ) (F : ℂ → ℂ)
    (hF : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℂ F
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) :
    IntervalIntegrable
      (fun θ : ℝ => vF 1 ((M : ℝ) - 1 / 2) F (u, θ)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro θ hθ
  have hparam : ContinuousAt
      (fun t : ℝ => vMap 1 ((M : ℝ) - 1 / 2) (u, t)) θ := by
    simp only [vMap]
    fun_prop
  have hFcont : ContinuousAt F
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := (hF θ hθ).continuousAt
  have hcomp : ContinuousAt
      (fun t : ℝ => F (vMap 1 ((M : ℝ) - 1 / 2) (u, t))) θ := by
    exact ContinuousAt.comp (g := F)
      (f := fun t : ℝ => vMap 1 ((M : ℝ) - 1 / 2) (u, t))
      (x := θ) hFcont hparam
  have hmul : ContinuousAt
      (fun θ : ℝ => (1 : ℂ) *
        F (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) θ :=
    continuousAt_const.mul hcomp
  change ContinuousWithinAt
    (fun θ : ℝ => (1 : ℂ) *
      F (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) (Set.uIcc 0 1) θ
  exact hmul.continuousWithinAt

private theorem poleKernel_differentiableAt
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (d : ℝ) {z : ℂ}
    (hz : z ≠ (M : ℂ)) :
    DifferentiableAt ℂ (poleKernel m M χ d) z := by
  change DifferentiableAt ℂ
    (fun w : ℂ => incompleteResidueSummand m χ d M /
      (w - (M : ℂ))) z
  have hnum : DifferentiableAt ℂ
      (fun _ : ℂ => incompleteResidueSummand m χ d M) z := by
    fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => w - (M : ℂ)) z := by
    fun_prop
  exact hnum.div hden (sub_ne_zero.mpr hz)

private theorem boundary_point_ne_pole
    (M : ℕ) (hM : 1 ≤ M) (R : ℝ) (hR : 0 < R)
    {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hedge : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    vMap 1 ((M : ℝ) - 1 / 2) (u, θ) ≠ (M : ℂ) := by
  have hnot := unit_strip_boundary_no_integer M hM R hR hθ₀ hθ₁ hedge
  intro hz
  apply hnot
  exact ⟨(M : ℤ), hz.symm⟩

/-- The residue-regularized kernel is holomorphic at the one pole in the
unit-width strip and differentiable at every other point of the strip. -/
private theorem regularizedKernel_differentiableAt_unit_strip
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) (u θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    DifferentiableAt ℂ (regularizedKernel m M χ (M : ℝ))
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := by
  let z := vMap 1 ((M : ℝ) - 1 / 2) (u, θ)
  by_cases hzM : z = (M : ℂ)
  · have hmain := weightedKernel_sub_residue_analyticAt m M hm χ hM (M : ℝ)
    change DifferentiableAt ℂ
      (dslope
        (Function.update
          (fun w : ℂ => (w - (M : ℂ)) *
            (saddleGaussian m (M : ℝ) w *
              cotangentKernel m (fun r => χ (r : ZMod m)) w))
          (M : ℂ) (incompleteResidueSummand m χ (M : ℝ) M))
        (M : ℂ)) z
    rw [hzM]
    exact hmain.differentiableAt
  · have hzInt : z ∉ Set.range (fun n : ℤ => (n : ℂ)) := by
      intro hq
      obtain ⟨q, hq⟩ := hq
      obtain ⟨hu, hθ, hqM⟩ := integer_point_in_unit_strip M hM q u θ
        hθ₀ hθ₁ (by change vMap 1 ((M : ℝ) - 1 / 2) (u, θ) = (q : ℂ); exact hq.symm)
      exact hzM (by simp [z, hu, hθ, hqM, vMap])
    have hraw := saddleGaussian_mul_kernel_differentiableAt_of_not_int
      m hm (fun r => χ (r : ZMod m)) (M : ℝ) hzInt
    have hRat : DifferentiableAt ℂ
        (fun w : ℂ => incompleteResidueSummand m χ (M : ℝ) M /
          (w - (M : ℂ))) z := by
      have hnum : DifferentiableAt ℂ
          (fun _ : ℂ => incompleteResidueSummand m χ (M : ℝ) M) z := by
        fun_prop
      have hden : DifferentiableAt ℂ (fun w : ℂ => w - (M : ℂ)) z := by
        fun_prop
      exact hnum.div hden (sub_ne_zero.mpr hzM)
    have hEq : regularizedKernel m M χ (M : ℝ) =ᶠ[𝓝 z]
        (fun w : ℂ => rawKernel m χ (M : ℝ) w -
          incompleteResidueSummand m χ (M : ℝ) M / (w - (M : ℂ))) := by
      filter_upwards [isOpen_ne.mem_nhds hzM] with w hw
      exact weightedKernel_sub_residue_eq_of_ne m M χ (M : ℝ) hw
    change DifferentiableAt ℂ (regularizedKernel m M χ (M : ℝ)) z
    exact (hraw.sub hRat).congr_of_eventuallyEq hEq

/-- Cauchy's theorem applies to the residue-regularized kernel on the
finite unit strip. The removable value at the interior integer is supplied
by the analytic continuation proved in `RegularizedCotangent`. -/
private theorem regularized_unitBoundary_eq_zero
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) (R : ℝ) :
    unitBoundary M R (regularizedKernel m M χ (M : ℝ)) = 0 := by
  have hzero := localParallelogramBoundary_eq_zero
    1 ((M : ℝ) - 1 / 2) R (regularizedKernel m M χ (M : ℝ))
    (by
      intro x hx
      rcases x with ⟨u, θ⟩
      rcases hx with ⟨hu, hθ⟩
      exact regularizedKernel_differentiableAt_unit_strip m M hm hM χ u θ
        hθ.1 hθ.2)
  simpa [unitBoundary] using hzero

/-- Away from the boundary pole, the raw kernel is the sum of its
holomorphic regularization and its simple principal part. -/
private theorem rawKernel_eq_regularized_add_pole
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (R : ℝ)
    {u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hedge : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1)
    (hM : 1 ≤ M) (hR : 0 < R) :
    rawKernel m χ (M : ℝ)
        (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) =
      regularizedKernel m M χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) +
        poleKernel m M χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := by
  have hz := boundary_point_ne_pole M hM R hR hθ₀ hθ₁ hedge
  have hformula := weightedKernel_sub_residue_eq_of_ne m M χ (M : ℝ) hz
  have hreg : regularizedKernel m M χ (M : ℝ)
      (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) =
      rawKernel m χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) -
        poleKernel m M χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := by
    simpa [regularizedKernel, poleKernel, rawKernel] using hformula
  calc
    _ = (rawKernel m χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) -
        poleKernel m M χ (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, θ))) +
          poleKernel m M χ (M : ℝ)
            (vMap 1 ((M : ℝ) - 1 / 2) (u, θ)) := by ring
    _ = _ := by rw [← hreg]

private theorem uIcc_zero_one_bounds {θ : ℝ}
    (hθ : θ ∈ Set.uIcc (0 : ℝ) 1) : 0 ≤ θ ∧ θ ≤ 1 := by
  rcases Set.mem_uIcc.mp hθ with h | h
  · exact h
  · constructor <;> linarith

/-- The finite boundary integral of the raw kernel is the boundary
contribution of its residue. -/
private theorem raw_unitBoundary_eq_residue
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) (R : ℝ) (hR : 0 < R) :
    unitBoundary M R (rawKernel m χ (M : ℝ)) =
      -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSummand m χ (M : ℝ) M := by
  let Freg := regularizedKernel m M χ (M : ℝ)
  let Fpole := poleKernel m M χ (M : ℝ)
  let r := incompleteResidueSummand m χ (M : ℝ) M
  have hreg := regularized_unitBoundary_eq_zero m M hm hM χ R
  have hpole : unitBoundary M R Fpole =
      r * unitPoleBoundary 1 (-1 / 2) R := by
    have htop (u : ℝ) : vG 1 ((M : ℝ) - 1 / 2) Fpole (u, 1) =
        r * (-lineDirection /
          (((1 / 2 : ℝ) : ℂ) + lineDirection * (u : ℂ))) := by
      simp only [vG, Fpole, poleKernel, vMap]
      norm_num
      dsimp [r]
      push_cast
      ring
    have hbottom (u : ℝ) : vG 1 ((M : ℝ) - 1 / 2) Fpole (u, 0) =
        r * (-lineDirection /
          (((-1 / 2 : ℝ) : ℂ) + lineDirection * (u : ℂ))) := by
      simp only [vG, Fpole, poleKernel, vMap]
      norm_num
      dsimp [r]
      push_cast
      ring
    have hright (θ : ℝ) : vF 1 ((M : ℝ) - 1 / 2) Fpole (R, θ) =
        r * ((1 : ℂ) /
          (((-1 / 2 : ℝ) : ℂ) + lineDirection * (R : ℂ) + (1 : ℂ) * (θ : ℂ))) := by
      simp only [vF, Fpole, poleKernel, vMap]
      norm_num
      dsimp [r]
      push_cast
      ring
    have hleft (θ : ℝ) : vF 1 ((M : ℝ) - 1 / 2) Fpole (-R, θ) =
        r * ((1 : ℂ) /
          (((-1 / 2 : ℝ) : ℂ) - lineDirection * (R : ℂ) + (1 : ℂ) * (θ : ℂ))) := by
      simp only [vF, Fpole, poleKernel, vMap]
      norm_num
      dsimp [r]
      push_cast
      ring
    simp only [unitBoundary, unitPoleBoundary]
    rw [intervalIntegral.integral_congr (fun u _ => htop u),
      intervalIntegral.integral_congr (fun u _ => hbottom u),
      intervalIntegral.integral_congr (fun θ _ => hright θ),
      intervalIntegral.integral_congr (fun θ _ => hleft θ)]
    simp only [intervalIntegral.integral_const_mul]
    dsimp [r]
    ring
  have hboundary : unitBoundary M R (rawKernel m χ (M : ℝ)) =
      unitBoundary M R Freg + unitBoundary M R Fpole := by
    simp only [unitBoundary]
    have htop (u : ℝ) :
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 1) =
          vG 1 ((M : ℝ) - 1 / 2) Freg (u, 1) +
            vG 1 ((M : ℝ) - 1 / 2) Fpole (u, 1) := by
      simp only [vG]
      rw [rawKernel_eq_regularized_add_pole m M χ R
        (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr rfl))) hM hR]
      ring
    have hbottom (u : ℝ) :
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 0) =
          vG 1 ((M : ℝ) - 1 / 2) Freg (u, 0) +
            vG 1 ((M : ℝ) - 1 / 2) Fpole (u, 0) := by
      simp only [vG]
      rw [rawKernel_eq_regularized_add_pole m M χ R
        (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl rfl))) hM hR]
      ring
    have hright (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
        vF 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (R, θ) =
          vF 1 ((M : ℝ) - 1 / 2) Freg (R, θ) +
            vF 1 ((M : ℝ) - 1 / 2) Fpole (R, θ) := by
      simp only [vF]
      rw [rawKernel_eq_regularized_add_pole m M χ R
        hθ₀ hθ₁ (Or.inr (Or.inl rfl)) hM hR]
      ring
    have hleft (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
        vF 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (-R, θ) =
          vF 1 ((M : ℝ) - 1 / 2) Freg (-R, θ) +
            vF 1 ((M : ℝ) - 1 / 2) Fpole (-R, θ) := by
      simp only [vF]
      rw [rawKernel_eq_regularized_add_pole m M χ R
        hθ₀ hθ₁ (Or.inl rfl) hM hR]
      ring
    have hintTopReg := horizontalBoundary_integrable M R 1 Freg
      (fun u => regularizedKernel_differentiableAt_unit_strip m M hm hM χ u 1
        (by norm_num) (by norm_num))
    have hintBottomReg := horizontalBoundary_integrable M R 0 Freg
      (fun u => regularizedKernel_differentiableAt_unit_strip m M hm hM χ u 0
        (by norm_num) (by norm_num))
    have hintRightReg := sideBoundary_integrable M R R Freg
      (fun θ hθ => regularizedKernel_differentiableAt_unit_strip m M hm hM χ R θ
        (uIcc_zero_one_bounds hθ).1 (uIcc_zero_one_bounds hθ).2)
    have hintLeftReg := sideBoundary_integrable M R (-R) Freg
      (fun θ hθ => regularizedKernel_differentiableAt_unit_strip m M hm hM χ (-R) θ
        (uIcc_zero_one_bounds hθ).1 (uIcc_zero_one_bounds hθ).2)
    have hintTopPole := horizontalBoundary_integrable M R 1 Fpole
      (fun u => poleKernel_differentiableAt m M χ (M : ℝ)
        (boundary_point_ne_pole M hM R hR (by norm_num) (by norm_num)
          (Or.inr (Or.inr (Or.inr rfl)))) )
    have hintBottomPole := horizontalBoundary_integrable M R 0 Fpole
      (fun u => poleKernel_differentiableAt m M χ (M : ℝ)
        (boundary_point_ne_pole M hM R hR (by norm_num) (by norm_num)
          (Or.inr (Or.inr (Or.inl rfl)))) )
    have hintRightPole := sideBoundary_integrable M R R Fpole
      (fun θ hθ => poleKernel_differentiableAt m M χ (M : ℝ)
        (boundary_point_ne_pole M hM R hR
          (uIcc_zero_one_bounds hθ).1
          (uIcc_zero_one_bounds hθ).2 (Or.inr (Or.inl rfl))))
    have hintLeftPole := sideBoundary_integrable M R (-R) Fpole
      (fun θ hθ => poleKernel_differentiableAt m M χ (M : ℝ)
        (boundary_point_ne_pole M hM R hR
          (uIcc_zero_one_bounds hθ).1
          (uIcc_zero_one_bounds hθ).2 (Or.inl rfl)))
    rw [intervalIntegral.integral_congr (fun u _ => htop u),
      intervalIntegral.integral_congr (fun u _ => hbottom u),
      intervalIntegral.integral_congr (fun θ hθ =>
        hright θ (uIcc_zero_one_bounds hθ).1 (uIcc_zero_one_bounds hθ).2),
      intervalIntegral.integral_congr (fun θ hθ =>
        hleft θ (uIcc_zero_one_bounds hθ).1 (uIcc_zero_one_bounds hθ).2)]
    rw [intervalIntegral.integral_add hintTopReg hintTopPole,
      intervalIntegral.integral_add hintBottomReg hintBottomPole,
      intervalIntegral.integral_add hintRightReg hintRightPole,
      intervalIntegral.integral_add hintLeftReg hintLeftPole]
    abel
  rw [hboundary, hreg, hpole]
  have hunit := unitPoleBoundary_eq_neg_two_pi_I 1 (by norm_num) (-1 / 2) R
    (by norm_num) (by norm_num) hR
  rw [hunit]
  dsimp [r]
  ring

private theorem unitTopPoint (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (u : ℝ) :
    vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 1) =
      -lineDirection * fixedGaussianShiftIntegrand m
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (M : ℂ) (1 / 2) u := by
  have hmap : vMap 1 ((M : ℝ) - 1 / 2) (u, 1) =
      (M : ℂ) + (1 / 2 : ℂ) + lineDirection * (u : ℂ) := by
    simp only [vMap]
    push_cast
    ring
  change -lineDirection *
      (saddleGaussian m (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, 1)) *
        cotangentKernel m (fun n => χ (n : ZMod m))
          (vMap 1 ((M : ℝ) - 1 / 2) (u, 1))) = _
  rw [hmap]
  have hdispl :
      ((M : ℂ) + (1 / 2 : ℂ) + lineDirection * (u : ℂ)) -
        ((M : ℝ) : ℂ) = (1 / 2 : ℂ) + lineDirection * (u : ℂ) := by
    push_cast
    norm_cast
    ring
  unfold saddleGaussian fixedGaussianShiftIntegrand
  rw [hdispl]
  apply congrArg (fun w : ℂ => -lineDirection * w)
  congr 1 <;> push_cast <;> ring

private theorem unitBottomPoint (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (u : ℝ) :
    vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 0) =
      -lineDirection * fixedGaussianShiftIntegrand m
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (M : ℂ) (-1 / 2) u := by
  have hmap : vMap 1 ((M : ℝ) - 1 / 2) (u, 0) =
      (M : ℂ) - (1 / 2 : ℂ) + lineDirection * (u : ℂ) := by
    simp only [vMap]
    push_cast
    ring
  change -lineDirection *
      (saddleGaussian m (M : ℝ)
          (vMap 1 ((M : ℝ) - 1 / 2) (u, 0)) *
        cotangentKernel m (fun n => χ (n : ZMod m))
          (vMap 1 ((M : ℝ) - 1 / 2) (u, 0))) = _
  rw [hmap]
  have hdispl :
      ((M : ℂ) - (1 / 2 : ℂ) + lineDirection * (u : ℂ)) -
        ((M : ℝ) : ℂ) = -(1 / 2 : ℂ) + lineDirection * (u : ℂ) := by
    push_cast
    norm_cast
    ring
  unfold saddleGaussian fixedGaussianShiftIntegrand
  rw [hdispl]
  apply congrArg (fun w : ℂ => -lineDirection * w)
  congr 1 <;> push_cast <;> ring

/-- The two horizontal sides of the finite unit strip converge to the two
fixed midpoint contours at its upper and lower edges. -/
private theorem unitHorizontalIntegrals_tendsto
    (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    Tendsto (fun R : ℝ =>
      ∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 1))
      atTop (nhds (-lineDirection * ∫ u : ℝ,
        fixedGaussianShiftIntegrand m
          (cotangentKernel m (fun n => χ (n : ZMod m)))
          (M : ℂ) (1 / 2) u)) ∧
    Tendsto (fun R : ℝ =>
      ∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 0))
      atTop (nhds (-lineDirection * ∫ u : ℝ,
        fixedGaussianShiftIntegrand m
          (cotangentKernel m (fun n => χ (n : ZMod m)))
          (M : ℂ) (-1 / 2) u)) := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  have htopCross : ((M : ℝ) + 1 / 2) ∉ Set.range
      (fun n : ℤ => (n : ℝ)) := by
    apply real_not_integer_of_between_consecutive_ints (M : ℤ)
      ((M : ℝ) + 1 / 2)
    · have h : (M : ℝ) < (M : ℝ) + 1 / 2 := by linarith
      exact_mod_cast h
    · have h : (M : ℝ) + 1 / 2 < (M : ℝ) + 1 := by linarith
      exact_mod_cast h
  have hbottomCross : ((M : ℝ) + (-1 / 2)) ∉ Set.range
      (fun n : ℤ => (n : ℝ)) := by
    apply real_not_integer_of_between_consecutive_ints ((M : ℤ) - 1)
      ((M : ℝ) + (-1 / 2))
    · have hcast : (((M : ℤ) - 1 : ℤ) : ℝ) = (M : ℝ) - 1 := by
        push_cast
        ring
      rw [hcast]
      linarith
    · have hcast : ((((M : ℤ) - 1 + 1 : ℤ) : ℝ)) = (M : ℝ) := by simp
      rw [hcast]
      linarith
  have htopInt := fixedGaussianShiftIntegrand_integrable m hm χnat
    (M : ℝ) (1 / 2) htopCross
  have hbottomInt := fixedGaussianShiftIntegrand_integrable m hm χnat
    (M : ℝ) (-1 / 2) hbottomCross
  have htopLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 1))
      atTop (nhds (-lineDirection * ∫ u : ℝ,
        fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
          (M : ℂ) (1 / 2) u)) := by
    have h := intervalIntegral_tendsto_integral htopInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    have hEq (R : ℝ) :
        (∫ u : ℝ in -R..R,
          vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 1)) =
          -lineDirection * ∫ u : ℝ in -R..R,
            fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
              (M : ℂ) (1 / 2) u := by
      calc
        _ = ∫ u : ℝ in -R..R, -lineDirection *
            fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
              (M : ℂ) (1 / 2) u := by
                apply intervalIntegral.integral_congr
                intro u _
                exact unitTopPoint m M χ u
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    apply hmul.congr'
    filter_upwards with R
    exact (hEq R).symm
  have hbottomLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R,
        vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 0))
      atTop (nhds (-lineDirection * ∫ u : ℝ,
        fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
          (M : ℂ) (-1 / 2) u)) := by
    have h := intervalIntegral_tendsto_integral hbottomInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    have hEq (R : ℝ) :
        (∫ u : ℝ in -R..R,
          vG 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (u, 0)) =
          -lineDirection * ∫ u : ℝ in -R..R,
            fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
              (M : ℂ) (-1 / 2) u := by
      calc
        _ = ∫ u : ℝ in -R..R, -lineDirection *
            fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
              (M : ℂ) (-1 / 2) u := by
                apply intervalIntegral.integral_congr
                intro u _
                exact unitBottomPoint m M χ u
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    apply hmul.congr'
    filter_upwards with R
    exact (hEq R).symm
  exact ⟨by simpa [χnat] using htopLim, by simpa [χnat] using hbottomLim⟩

/-- The sides of the finite unit strip vanish as their horizontal extent
tends to infinity. The change of parameter `θ ↦ θ/m` puts the segment in
the conductor-width strip used by the Gaussian tail estimate. -/
private theorem unitSideIntegral_tendsto_zero
    (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (ε : ℝ) (hε : |ε| = 1) :
    Tendsto (fun R : ℝ =>
      ∫ θ : ℝ in 0..1,
        vF 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (ε * R, θ))
      atTop (nhds 0) := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  let δ : ℝ := (M : ℝ) - 1 / 2
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
  let C : ℝ := stripKernelBound m χnat
  have hbound (R : ℝ) (hR : 4 * (m : ℝ) ≤ R) :
      ‖∫ θ : ℝ in 0..1,
          vF 1 δ (rawKernel m χ (M : ℝ)) (ε * R, θ)‖ ≤
        C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2) := by
    have hpt : ∀ θ ∈ Ι (0 : ℝ) 1,
        ‖vF 1 δ (rawKernel m χ (M : ℝ)) (ε * R, θ)‖ ≤
          C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2) := by
      intro θ hθ
      have hθ' : 0 < θ ∧ θ ≤ 1 := by simpa using hθ
      have hθb : 0 ≤ θ ∧ θ ≤ 1 := ⟨le_of_lt hθ'.1, hθ'.2⟩
      have hmRpos : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) hmR
      have hθshift : |(θ - 1 / 2) / (m : ℝ)| ≤ 1 := by
        have hnum : |θ - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hθb.1, hθb.2]
        have hnum' : |θ - 1 / 2| ≤ 1 := le_trans hnum (by norm_num)
        rw [abs_div, abs_of_pos hmRpos]
        calc
          |θ - 1 / 2| / (m : ℝ) ≤ 1 / (m : ℝ) :=
            div_le_div_of_nonneg_right hnum' (le_of_lt hmRpos)
          _ ≤ 1 := (div_le_one hmRpos).2 hmR
      have hmap : vMap 1 δ (ε * R, θ) =
          stripPoint m (M : ℝ) (ε * R) ((θ - 1 / 2) / (m : ℝ)) := by
        simp [vMap, stripPoint, δ]
        push_cast
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp [hmC]
        ring
      have hRnonneg : 0 ≤ R := by linarith [hR, hmR]
      have hεsq : ε ^ 2 = 1 := by nlinarith [sq_abs ε, hε]
      have hεRabs : |ε * R| = R := by
        rw [abs_mul, hε, abs_of_nonneg hRnonneg]
        ring
      have htail := saddleGaussian_mul_cotangentKernel_strip_norm_le_abs
        m hm χnat (M : ℝ) ((θ - 1 / 2) / (m : ℝ)) (ε * R) hθshift (by
          rw [hεRabs]
          exact hR)
      have htail' : ‖saddleGaussian m (M : ℝ)
          (stripPoint m (M : ℝ) (ε * R) ((θ - 1 / 2) / (m : ℝ))) *
          cotangentKernel m χnat
            (stripPoint m (M : ℝ) (ε * R) ((θ - 1 / 2) / (m : ℝ)))‖ ≤
          C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2) := by
        have hsquare : (ε * R) ^ 2 = R ^ 2 := by rw [mul_pow, hεsq]; ring
        rw [hsquare] at htail
        simpa [C] using htail
      change ‖(1 : ℂ) *
          (saddleGaussian m (M : ℝ) (vMap 1 δ (ε * R, θ)) *
            cotangentKernel m χnat (vMap 1 δ (ε * R, θ)))‖ ≤ _
      rw [hmap]
      simpa [C, χnat, δ, rawKernel, norm_mul] using htail'
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ : ℝ => vF 1 δ (rawKernel m χ (M : ℝ)) (ε * R, θ))
      (C := C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) hpt
    simpa [δ, C] using hnorm
  have hlim : Tendsto (fun R : ℝ => C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2))
      atTop (nhds 0) := by
    have h := closingSide_gaussian_tendsto_zero m hm χnat
    have hmRne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have h' := h.const_mul (1 / (m : ℝ))
    have heq : (fun R : ℝ => C * Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) =
        fun R => (1 / (m : ℝ)) *
          ((m : ℝ) * stripKernelBound m χnat *
            Real.exp (-(Real.pi / (m : ℝ)) * R ^ 2)) := by
      funext R
      dsimp [C]
      field_simp [hmRne]
    rw [heq]
    simpa [hmRne] using h'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun R => norm_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (4 * (m : ℝ))] with R hR
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound R hR
  · exact hlim

private theorem unitSideIntegral_right_tendsto_zero
    (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    Tendsto (fun R : ℝ =>
      ∫ θ : ℝ in 0..1,
        vF 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (R, θ))
      atTop (nhds 0) := by
  simpa using unitSideIntegral_tendsto_zero m M hm χ 1 (by norm_num)

private theorem unitSideIntegral_left_tendsto_zero
    (m M : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    Tendsto (fun R : ℝ =>
      ∫ θ : ℝ in 0..1,
        vF 1 ((M : ℝ) - 1 / 2) (rawKernel m χ (M : ℝ)) (-R, θ))
      atTop (nhds 0) := by
  simpa using unitSideIntegral_tendsto_zero m M hm χ (-1) (by norm_num)

/-- The two fixed midpoint contours on the sides of an integer branch differ
by the residue at that integer. This jump is derived from the finite
parallelogram Cauchy formula and the Gaussian tail estimates. -/
theorem fixedGaussianShiftContour_jump_at_integer
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) :
    fixedGaussianShiftContour m
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (M : ℂ) (1 / 2) -
      fixedGaussianShiftContour m
        (cotangentKernel m (fun n => χ (n : ZMod m)))
        (M : ℂ) (-1 / 2) =
      -incompleteResidueSummand m χ (M : ℝ) M := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  let topInt : ℂ := ∫ u : ℝ,
    fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
      (M : ℂ) (1 / 2) u
  let bottomInt : ℂ := ∫ u : ℝ,
    fixedGaussianShiftIntegrand m (cotangentKernel m χnat)
      (M : ℂ) (-1 / 2) u
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hK : K ≠ 0 := by
    dsimp [K]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨htop, hbottom⟩ := unitHorizontalIntegrals_tendsto m M hm χ
  have hright := unitSideIntegral_right_tendsto_zero m M hm χ
  have hleft := unitSideIntegral_left_tendsto_zero m M hm χ
  have hcontourLim : Tendsto
      (fun R : ℝ => unitBoundary M R (rawKernel m χ (M : ℝ)))
      atTop (nhds ((-lineDirection * topInt) - (-lineDirection * bottomInt))) := by
    simpa [unitBoundary, topInt, bottomInt, χnat] using
      ((htop.sub hbottom).add hright).sub hleft
  let residue : ℂ := incompleteResidueSummand m χ (M : ℝ) M
  have hconstantEq :
      (fun R : ℝ => unitBoundary M R (rawKernel m χ (M : ℝ))) =ᶠ[atTop]
        (fun _ : ℝ => -K * residue) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    simpa [K, residue] using raw_unitBoundary_eq_residue m M hm hM χ R hR
  have hresidueLim : Tendsto
      (fun R : ℝ => unitBoundary M R (rawKernel m χ (M : ℝ)))
      atTop (nhds (-K * residue)) :=
    Tendsto.congr' hconstantEq.symm tendsto_const_nhds
  have hboundaryValue :
      (-lineDirection * topInt) - (-lineDirection * bottomInt) =
        -K * residue := tendsto_nhds_unique hcontourLim hresidueLim
  have hscaled :
      fixedGaussianShiftContour m (cotangentKernel m χnat)
          (M : ℂ) (1 / 2) -
        fixedGaussianShiftContour m (cotangentKernel m χnat)
          (M : ℂ) (-1 / 2) =
        (1 / K) * ((-lineDirection * topInt) -
          (-lineDirection * bottomInt)) := by
    unfold fixedGaussianShiftContour
    dsimp [topInt, bottomInt]
    field_simp [hK]
    ring
  rw [hscaled, hboundaryValue]
  dsimp [K, residue]
  field_simp [hK]

/-- The left limit in the manuscript's `p`-parameter uses the contour just
above the integer crossing, since `δ = N + (m-p)/2` decreases as `p`
increases. -/
def leadingC0_left_lateral_at_integer (m M : ℕ)
    (χ : DirichletCharacter ℂ m) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
    fixedGaussianShiftContour m
      (cotangentKernel m (fun n => χ (n : ZMod m)))
      (M : ℂ) (1 / 2)

/-- The right limit in the manuscript's `p`-parameter uses the contour just
below the integer crossing. -/
def leadingC0_right_lateral_at_integer (m M : ℕ)
    (χ : DirichletCharacter ℂ m) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
    fixedGaussianShiftContour m
      (cotangentKernel m (fun n => χ (n : ZMod m)))
      (M : ℂ) (-1 / 2)

/-- The two one-sided values of the leading coefficient at an integer
branch change differ by the phase-weighted residue. No jump formula is
assumed: it follows from `fixedGaussianShiftContour_jump_at_integer`. -/
theorem leadingC0_lateral_jump_at_integer
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) :
    leadingC0_left_lateral_at_integer m M χ -
      leadingC0_right_lateral_at_integer m M χ =
        -Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          incompleteResidueSummand m χ (M : ℝ) M := by
  unfold leadingC0_left_lateral_at_integer
    leadingC0_right_lateral_at_integer
  rw [show
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          fixedGaussianShiftContour m
            (cotangentKernel m (fun n => χ (n : ZMod m)))
            (M : ℂ) (1 / 2) -
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          fixedGaussianShiftContour m
            (cotangentKernel m (fun n => χ (n : ZMod m)))
            (M : ℂ) (-1 / 2) =
        Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (fixedGaussianShiftContour m
              (cotangentKernel m (fun n => χ (n : ZMod m)))
              (M : ℂ) (1 / 2) -
            fixedGaussianShiftContour m
              (cotangentKernel m (fun n => χ (n : ZMod m)))
              (M : ℂ) (-1 / 2)) by ring]
  rw [fixedGaussianShiftContour_jump_at_integer m M hm hM χ]
  ring

/-- The same jump written in the explicit form used for the cotangent
residue: the character value times the quadratic phase at the crossing. -/
theorem leadingC0_lateral_jump_explicit
    (m M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) :
    leadingC0_left_lateral_at_integer m M χ -
      leadingC0_right_lateral_at_integer m M χ =
        -Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
          (χ (M : ZMod m) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * (M : ℂ) ^ 2 /
              (m : ℂ))) := by
  rw [leadingC0_lateral_jump_at_integer m M hm hM χ]
  simp only [incompleteResidueSummand]
  congr 1
  congr 1
  congr 1
  push_cast
  ring

/-- The real-valued saddle location `N + (m-p)/2`. -/
def saddleDeltaReal (m N : ℕ) (p : ℝ) : ℝ :=
  (N : ℝ) + ((m : ℝ) - p) / 2

/-- The value of `p` at which the saddle crosses the integer `M`. -/
def branchCrossingP (m N M : ℕ) : ℝ :=
  (m : ℝ) + 2 * (N : ℝ) - 2 * (M : ℝ)

private theorem saddleDeltaReal_left_tendsto
    (m N M : ℕ) :
    Tendsto (saddleDeltaReal m N)
      (𝓝[<] (branchCrossingP m N M)) (𝓝[>] (M : ℝ)) := by
  let p₀ := branchCrossingP m N M
  have hp₀ : saddleDeltaReal m N p₀ = (M : ℝ) := by
    dsimp [p₀, saddleDeltaReal, branchCrossingP]
    ring
  have hcont : Tendsto (saddleDeltaReal m N) (𝓝 p₀) (𝓝 (M : ℝ)) := by
    have hc : ContinuousAt
        (fun p : ℝ => (N : ℝ) + ((m : ℝ) - p) / 2) p₀ := by
      fun_prop
    change Tendsto (fun p : ℝ => (N : ℝ) + ((m : ℝ) - p) / 2)
      (𝓝 p₀) (𝓝 (M : ℝ))
    rw [← hp₀]
    exact hc.tendsto
  apply (tendsto_nhdsWithin_iff).2
  refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : p < p₀ := by simpa [p₀] using hp
  have hdiff : saddleDeltaReal m N p - (M : ℝ) = (p₀ - p) / 2 := by
    dsimp [p₀, saddleDeltaReal, branchCrossingP]
    ring
  have hpos : 0 < saddleDeltaReal m N p - (M : ℝ) := by
    rw [hdiff]
    linarith
  exact (sub_pos.mp hpos)

private theorem saddleDeltaReal_right_tendsto
    (m N M : ℕ) :
    Tendsto (saddleDeltaReal m N)
      (𝓝[>] (branchCrossingP m N M)) (𝓝[<] (M : ℝ)) := by
  let p₀ := branchCrossingP m N M
  have hp₀ : saddleDeltaReal m N p₀ = (M : ℝ) := by
    dsimp [p₀, saddleDeltaReal, branchCrossingP]
    ring
  have hcont : Tendsto (saddleDeltaReal m N) (𝓝 p₀) (𝓝 (M : ℝ)) := by
    have hc : ContinuousAt
        (fun p : ℝ => (N : ℝ) + ((m : ℝ) - p) / 2) p₀ := by
      fun_prop
    change Tendsto (fun p : ℝ => (N : ℝ) + ((m : ℝ) - p) / 2)
      (𝓝 p₀) (𝓝 (M : ℝ))
    rw [← hp₀]
    exact hc.tendsto
  apply (tendsto_nhdsWithin_iff).2
  refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : p₀ < p := by simpa [p₀] using hp
  have hdiff : saddleDeltaReal m N p - (M : ℝ) = (p₀ - p) / 2 := by
    dsimp [p₀, saddleDeltaReal, branchCrossingP]
    ring
  have hneg : saddleDeltaReal m N p - (M : ℝ) < 0 := by
    rw [hdiff]
    linarith
  exact (sub_neg.mp hneg)

/-- As `p` approaches the crossing from the left, the saddle approaches the
integer from the right. The contour limit theorem therefore identifies the
left-hand value of `C₀` with the fixed contour above the crossing. -/
theorem leadingC0_left_limit_at_branch_crossing
    (m N M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) :
    Tendsto
      (fun p => leadingC0 m N
        (cotangentKernel m (fun n => χ (n : ZMod m))) p)
      (𝓝[<] (branchCrossingP m N M))
      (𝓝 (leadingC0_left_lateral_at_integer m M χ)) := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  have hδ := saddleDeltaReal_left_tendsto m N M
  have hJ0 := (contourJ_right_limit_at_branch_endpoint m M hm χnat).comp hδ
  have hshift : (M : ℝ) + 1 / 2 - (M : ℝ) = 1 / 2 := by ring
  have hJ : Tendsto
      (fun p => contourJ m (cotangentKernel m χnat)
        ((saddleDeltaReal m N p : ℝ) : ℂ))
      (𝓝[<] (branchCrossingP m N M))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χnat)
        (M : ℂ) (1 / 2))) := by
    change Tendsto
      (fun p => contourJ m (cotangentKernel m χnat)
        ((saddleDeltaReal m N p : ℝ) : ℂ))
      (𝓝[<] (branchCrossingP m N M))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χnat)
        (M : ℂ) ((M : ℝ) + 1 / 2 - (M : ℝ)))) at hJ0
    simpa only [hshift] using hJ0
  have hparam : ∀ p : ℝ,
      saddleDelta m N p = (saddleDeltaReal m N p : ℂ) := by
    intro p
    dsimp [saddleDelta, saddleDeltaReal]
    push_cast
    ring
  have hJ' : Tendsto
      (fun p => contourJ m (cotangentKernel m χnat) (saddleDelta m N p))
      (𝓝[<] (branchCrossingP m N M))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χnat)
        ((M : ℂ)) (1 / 2))) := by
    apply hJ.congr'
    filter_upwards with p
    rw [← hparam p]
  simpa [leadingC0_left_lateral_at_integer, leadingC0, χnat,
      fixedGaussianShiftContour] using
    hJ'.const_mul (Complex.exp (-Complex.I * (Real.pi : ℂ) / 8))

/-- From the right in `p`, the saddle approaches the integer from the left,
so the adjacent lower branch supplies the other lateral value. -/
theorem leadingC0_right_limit_at_branch_crossing
    (m N M : ℕ) (hm : 0 < m) (hM : 1 ≤ M)
    (χ : DirichletCharacter ℂ m) :
    Tendsto
      (fun p => leadingC0 m N
        (cotangentKernel m (fun n => χ (n : ZMod m))) p)
      (𝓝[>] (branchCrossingP m N M))
      (𝓝 (leadingC0_right_lateral_at_integer m M χ)) := by
  let χnat : ℕ → ℂ := fun n => χ (n : ZMod m)
  have hδ := saddleDeltaReal_right_tendsto m N M
  have hprev : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hMreal : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    exact_mod_cast hprev
  have hcenter : (((M - 1 : ℕ) : ℝ) : ℂ) + 1 = (M : ℂ) := by
    exact_mod_cast hMreal
  have hshiftR : ((M - 1 : ℕ) : ℝ) + 1 / 2 - (M : ℝ) = -1 / 2 := by
    rw [← hMreal]
    ring
  have hJ0 := contourJ_left_limit_at_branch_endpoint m (M - 1) hm χnat
  have hJbase : Tendsto
      (fun δ : ℝ => contourJ m (cotangentKernel m χnat) (δ : ℂ))
      (𝓝[<] (M : ℝ))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χnat)
        (M : ℂ) (-1 / 2))) := by
    simpa only [hMreal, hcenter, hshiftR] using hJ0
  have hJ := hJbase.comp hδ
  have hparam : ∀ p : ℝ,
      saddleDelta m N p = (saddleDeltaReal m N p : ℂ) := by
    intro p
    dsimp [saddleDelta, saddleDeltaReal]
    push_cast
    ring
  have hJ' : Tendsto
      (fun p => contourJ m (cotangentKernel m χnat) (saddleDelta m N p))
      (𝓝[>] (branchCrossingP m N M))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χnat)
        ((M : ℂ)) (-1 / 2))) := by
    apply hJ.congr'
    filter_upwards with p
    change contourJ m (cotangentKernel m χnat)
        ((saddleDeltaReal m N p : ℝ) : ℂ) =
      contourJ m (cotangentKernel m χnat) (saddleDelta m N p)
    rw [← hparam p]
  have htarget := hJ'.const_mul (Complex.exp (-Complex.I * (Real.pi : ℂ) / 8))
  simpa [leadingC0_right_lateral_at_integer, leadingC0, χnat,
    fixedGaussianShiftContour] using htarget

#print axioms fixedGaussianShiftContour_jump_at_integer
#print axioms leadingC0_lateral_jump_at_integer
#print axioms leadingC0_lateral_jump_explicit
#print axioms leadingC0_left_limit_at_branch_crossing
#print axioms leadingC0_right_limit_at_branch_crossing

end DirichletHeat.C0.UnitBranchJump

end
