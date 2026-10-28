import C0.ParallelogramGreen
import C0.ContourShiftAlgebra
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

/-!
# Cauchy's theorem on the finite saddle parallelogram

The map below pulls a holomorphic function on `ℂ` back to the real
parameter rectangle for the two saddle lines and their finite connecting
sides. Green's theorem then proves that its oriented boundary integral is
zero. This module treats entire integrands; poles are handled separately.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Interval

namespace DirichletHeat.C0.ParallelogramCauchy

open DirichletHeat.C0.ParallelogramGreen
open DirichletHeat.C0.Prop48Remark42

/-- Parameterization of the parallelogram joining two saddle lines. -/
def pMap (m : ℕ) (δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  (δ : ℂ) + lineDirection * (x.1 : ℂ) + (m : ℂ) * (x.2 : ℂ)

/-- Real derivative of `pMap`. -/
def pMapD (m : ℕ) : ℝ × ℝ →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight lineDirection +
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight (m : ℂ)

/-- Horizontal component of the pulled-back boundary form. -/
def pF (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (m : ℂ) * F (pMap m δ x)

/-- Vertical component of the pulled-back boundary form. -/
def pG (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -lineDirection * F (pMap m δ x)

theorem map_hasF (m : ℕ) (δ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (pMap m δ) (pMapD m) x := by
  have h := (pMapD m).hasFDerivAt (x := x)
  have h' := h.const_add (δ : ℂ)
  convert h' using 1 <;>
    ext y <;>
    simp [pMap, pMapD, ContinuousLinearMap.smulRight_apply] <;>
    ring

theorem Fderiv_map (m : ℕ) (δ : ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (pMap m δ) x = pMapD m :=
  (map_hasF m δ x).fderiv

theorem pF_hasF (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (x : ℝ × ℝ) :
    HasFDerivAt (pF m δ F) ((m : ℂ) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (pMap m δ y))
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m) x := by
    have hF' := (hF (pMap m δ x)).hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (map_hasF m δ x)
  have hsmul := hcomp.const_smul (m : ℂ)
  convert hsmul using 1 <;> rfl

theorem pF_hasF_of_at (m : ℕ) (δ : ℝ) (F : ℂ → ℂ)
    (x : ℝ × ℝ) (hF : DifferentiableAt ℂ F (pMap m δ x)) :
    HasFDerivAt (pF m δ F) ((m : ℂ) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (pMap m δ y))
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m) x := by
    have hF' := hF.hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (map_hasF m δ x)
  have hsmul := hcomp.const_smul (m : ℂ)
  convert hsmul using 1 <;> rfl

theorem pG_hasF (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (x : ℝ × ℝ) :
    HasFDerivAt (pG m δ F) ((-lineDirection) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (pMap m δ y))
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m) x := by
    have hF' := (hF (pMap m δ x)).hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (map_hasF m δ x)
  have hsmul := hcomp.const_smul (-lineDirection)
  convert hsmul using 1 <;> rfl

theorem pG_hasF_of_at (m : ℕ) (δ : ℝ) (F : ℂ → ℂ)
    (x : ℝ × ℝ) (hF : DifferentiableAt ℂ F (pMap m δ x)) :
    HasFDerivAt (pG m δ F) ((-lineDirection) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)) x := by
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ => F (pMap m δ y))
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m) x := by
    have hF' := hF.hasFDerivAt.restrictScalars ℝ
    exact HasFDerivAt.comp x hF' (map_hasF m δ x)
  have hsmul := hcomp.const_smul (-lineDirection)
  convert hsmul using 1 <;> rfl

def pFderiv (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℂ := (m : ℂ) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)

def pGderiv (m : ℕ) (δ : ℝ) (F : ℂ → ℂ) (x : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℂ := (-lineDirection) •
      ((fderiv ℂ F (pMap m δ x)).restrictScalars ℝ ∘L pMapD m)

theorem pulledBack_divergence_zero (m : ℕ) (δ : ℝ) (F : ℂ → ℂ)
    (x : ℝ × ℝ) :
    pFderiv m δ F x (1, 0) + pGderiv m δ F x (0, 1) = 0 := by
  simp [pFderiv, pGderiv, pMapD, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply]
  ring

/-- The oriented boundary integral of an entire function over the finite
parallelogram joining the two saddle lines is zero. -/
theorem entireParallelogramBoundary_eq_zero
    (m : ℕ) (δ R : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    ((∫ u : ℝ in -R..R, pG m δ F (u, 1)) -
        ∫ u : ℝ in -R..R, pG m δ F (u, 0)) +
      (∫ θ : ℝ in 0..1, pF m δ F (R, θ)) -
        ∫ θ : ℝ in 0..1, pF m δ F (-R, θ) = 0 := by
  have hFreal : Differentiable ℝ F := hF.restrictScalars (𝕜 := ℝ)
  have hmap : Differentiable ℝ (pMap m δ) := by
    convert (pMapD m).differentiable.const_add (δ : ℂ) using 1 <;>
      funext x <;>
      simp [pMap, pMapD, ContinuousLinearMap.smulRight_apply] <;>
      ring
  have hpf : Differentiable ℝ (pF m δ F) := by
    change Differentiable ℝ (fun x : ℝ × ℝ => (m : ℂ) • F (pMap m δ x))
    exact (hFreal.comp hmap).const_smul (m : ℂ)
  have hpg : Differentiable ℝ (pG m δ F) := by
    change Differentiable ℝ (fun x : ℝ × ℝ => (-lineDirection) • F (pMap m δ x))
    exact (hFreal.comp hmap).const_smul (-lineDirection)
  have hgreen := rectangle_boundary_integral_eq_zero
      (pF m δ F) (pG m δ F) (pFderiv m δ F) (pGderiv m δ F)
      (-R) R 0 1
      hpf.continuous.continuousOn
      hpg.continuous.continuousOn
      (fun x hx => pF_hasF m δ F hF x)
      (fun x hx => pG_hasF m δ F hF x)
      (fun x hx => pulledBack_divergence_zero m δ F x)
  simpa using hgreen

/-- The same Cauchy theorem when differentiability is known only on the
finite parallelogram. This local form is intended for a meromorphic kernel
after its poles inside the region have been removed. -/
theorem localParallelogramBoundary_eq_zero
    (m : ℕ) (δ R : ℝ) (F : ℂ → ℂ)
    (hF : ∀ x ∈ Set.Icc (min (-R) R) (max (-R) R) ×ˢ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℂ F (pMap m δ x)) :
    ((∫ u : ℝ in -R..R, pG m δ F (u, 1)) -
        ∫ u : ℝ in -R..R, pG m δ F (u, 0)) +
      (∫ θ : ℝ in 0..1, pF m δ F (R, θ)) -
        ∫ θ : ℝ in 0..1, pF m δ F (-R, θ) = 0 := by
  let S : Set (ℝ × ℝ) :=
    Set.Icc (min (-R) R) (max (-R) R) ×ˢ Set.Icc (0 : ℝ) 1
  have hpF : DifferentiableOn ℝ (pF m δ F) S := by
    intro x hx
    have hcomp := (hF x hx).restrictScalars ℝ
    have hcomp' : DifferentiableAt ℝ (fun y : ℝ × ℝ => F (pMap m δ y)) x :=
      hcomp.comp x (map_hasF m δ x).differentiableAt
    change DifferentiableWithinAt ℝ
      (fun y : ℝ × ℝ => (m : ℂ) • F (pMap m δ y)) S x
    exact (hcomp'.const_smul (m : ℂ)).differentiableWithinAt
  have hpG : DifferentiableOn ℝ (pG m δ F) S := by
    intro x hx
    have hcomp := (hF x hx).restrictScalars ℝ
    have hcomp' : DifferentiableAt ℝ (fun y : ℝ × ℝ => F (pMap m δ y)) x :=
      hcomp.comp x (map_hasF m δ x).differentiableAt
    change DifferentiableWithinAt ℝ
      (fun y : ℝ × ℝ => (-lineDirection) • F (pMap m δ y)) S x
    exact (hcomp'.const_smul (-lineDirection)).differentiableWithinAt
  have hgreen := rectangle_boundary_integral_eq_zero
      (pF m δ F) (pG m δ F) (pFderiv m δ F) (pGderiv m δ F)
      (-R) R 0 1
      (hpF.continuousOn.mono (by
        intro x hx
        simpa [S, Set.uIcc] using hx))
      (hpG.continuousOn.mono (by
        intro x hx
        simpa [S, Set.uIcc] using hx))
      (fun x hx => by
        rcases hx with ⟨hx₁, hx₂⟩
        have hxS : x ∈ S := by
          exact ⟨Set.Ioo_subset_Icc_self hx₁,
            by simpa using Set.Ioo_subset_Icc_self hx₂⟩
        exact pF_hasF_of_at m δ F x (hF x hxS))
      (fun x hx => by
        rcases hx with ⟨hx₁, hx₂⟩
        have hxS : x ∈ S := by
          exact ⟨Set.Ioo_subset_Icc_self hx₁,
            by simpa using Set.Ioo_subset_Icc_self hx₂⟩
        exact pG_hasF_of_at m δ F x (hF x hxS))
      (fun x hx => pulledBack_divergence_zero m δ F x)
  simpa using hgreen

#print axioms entireParallelogramBoundary_eq_zero
#print axioms localParallelogramBoundary_eq_zero

end DirichletHeat.C0.ParallelogramCauchy

end
