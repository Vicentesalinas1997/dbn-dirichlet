import C0.ParallelogramCauchy
import C0.ContourGeometry
import C0.RegularizedCotangent
import C0.CotangentResidue
import Mathlib.Tactic

/-!
# Finite principal-part subtraction on the saddle parallelogram

This file constructs the analytic remainder after subtracting all crossed
integer poles, proves that its boundary integral vanishes, and develops the
residue calculation for Proposition 4.8.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace DirichletHeat.C0.FiniteResidueShift

open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.RegularizedCotangent

/-- The Gaussian-weighted concrete Dirichlet cotangent kernel. -/
def weightedKernel (m : ℕ) (χ : DirichletCharacter ℂ m) (δ : ℝ) (z : ℂ) : ℂ :=
  saddleGaussian m δ z * cotangentKernel m (fun k => χ (k : ZMod m)) z

/-- The crossed integer poles for a branch `M < δ < M+1`. -/
def crossedPoles (m M : ℕ) : Finset ℕ := Finset.Icc (M + 1) (M + m)

/-- The finite principal part that must be removed from the weighted kernel. -/
def principalPart (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ crossedPoles m M,
    incompleteResidueSummand m χ δ n / (z - (n : ℂ))

/-- The original kernel after subtracting all crossed simple principal parts,
defined away from the poles. -/
def unpatchedRemainder (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (z : ℂ) : ℂ :=
  weightedKernel m χ δ z - principalPart m M χ δ z

/-- Analytic continuation at one crossed pole, after subtracting that pole
and the other crossed principal parts. -/
def localRemainder (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  dslope
      (Function.update
        (fun w : ℂ => (w - (n : ℂ)) * weightedKernel m χ δ w)
        (n : ℂ) (incompleteResidueSummand m χ δ n))
      (n : ℂ) z -
    ∑ j ∈ (crossedPoles m M).erase n,
      incompleteResidueSummand m χ δ j / (z - (j : ℂ))

/-- The finite set of crossed integer points in the contour strip. -/
def crossedPolePoints (m M : ℕ) : Set ℂ :=
  {z | ∃ n ∈ crossedPoles m M, z = (n : ℂ)}

/-- The globally patched version of the principal-part remainder. At each
crossed pole, use the local analytic continuation proved below. -/
noncomputable def patchedRemainder (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if hz : ∃ n, n ∈ crossedPoles m M ∧ z = (n : ℂ) then
    localRemainder m M χ δ (Classical.choose hz) z
  else unpatchedRemainder m M χ δ z

private theorem natCast_eq_of_dist_lt_one {j n : ℕ}
    (h : dist (j : ℂ) (n : ℂ) < 1) : j = n := by
  have hnorm : ‖(j : ℂ) - (n : ℂ)‖ = |(j : ℝ) - (n : ℝ)| := by
    have hcast : (j : ℂ) - (n : ℂ) = (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) := by
      norm_cast
    calc
      ‖(j : ℂ) - (n : ℂ)‖ = ‖(((j : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ := by rw [hcast]
      _ = |(((j : ℤ) - (n : ℤ) : ℤ) : ℝ)| := Complex.norm_intCast _
      _ = |(j : ℝ) - (n : ℝ)| := by norm_cast
  have habs : |(j : ℝ) - (n : ℝ)| < 1 := by
    rw [dist_eq_norm] at h
    rw [hnorm] at h
    exact h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_of_lt hlt)
    have hgap : 1 ≤ ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n - j by omega)
    rw [hcast] at hgap
    have habs' : |(j : ℝ) - (n : ℝ)| = (n : ℝ) - (j : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (Nat.le_of_lt hlt)))]
      ring
    rw [habs'] at habs
    linarith
  · have hcast : ((j - n : ℕ) : ℝ) = (j : ℝ) - (n : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_of_lt hgt)
    have hgap : 1 ≤ ((j - n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ j - n by omega)
    rw [hcast] at hgap
    have habs' : |(j : ℝ) - (n : ℝ)| = (j : ℝ) - (n : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt hgt)))]
    rw [habs'] at habs
    linarith

/-- The local remainder is analytic at its pole. -/
theorem localRemainder_analyticAt
    (m M n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hn : n ∈ crossedPoles m M) :
    AnalyticAt ℂ (localRemainder m M χ δ n) (n : ℂ) := by
  have hnpos : 0 < n := by
    have hnlo := (Finset.mem_Icc.mp hn).1
    omega
  have hmain := weightedKernel_sub_residue_analyticAt m n hm χ hnpos δ
  have hsum : AnalyticAt ℂ
      (fun z : ℂ => ∑ j ∈ (crossedPoles m M).erase n,
        incompleteResidueSummand m χ δ j / (z - (j : ℂ))) (n : ℂ) := by
    refine Finset.analyticAt_fun_sum ((crossedPoles m M).erase n) ?_
    intro j hj
    have hne : j ≠ n := Finset.ne_of_mem_erase hj
    have hden : (n : ℂ) - (j : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have hnum : AnalyticAt ℂ (fun _ : ℂ => incompleteResidueSummand m χ δ j) (n : ℂ) :=
      analyticAt_const
    have hdenfun : AnalyticAt ℂ (fun z : ℂ => z - (j : ℂ)) (n : ℂ) := by
      fun_prop
    exact hnum.div hdenfun hden
  change AnalyticAt ℂ
    (fun z : ℂ =>
      dslope
        (Function.update
          (fun w : ℂ => (w - (n : ℂ)) * weightedKernel m χ δ w)
          (n : ℂ) (incompleteResidueSummand m χ δ n))
        (n : ℂ) z -
      ∑ j ∈ (crossedPoles m M).erase n,
        incompleteResidueSummand m χ δ j / (z - (j : ℂ))) (n : ℂ)
  exact hmain.sub hsum

/-- Off its own pole, the local continuation agrees with subtracting the
corresponding residue from the original kernel. -/
theorem localRemainder_eq_unpatched_of_ne
    (m M n : ℕ) (_hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hn : n ∈ crossedPoles m M) {z : ℂ} (hz : z ≠ (n : ℂ)) :
    localRemainder m M χ δ n z = unpatchedRemainder m M χ δ z := by
  have hlocal := weightedKernel_sub_residue_eq_of_ne m n χ δ hz
  have hlocal' :
      dslope
        (Function.update
          (fun w : ℂ => (w - (n : ℂ)) * weightedKernel m χ δ w)
          (n : ℂ) (incompleteResidueSummand m χ δ n))
        (n : ℂ) z =
      weightedKernel m χ δ z - incompleteResidueSummand m χ δ n / (z - (n : ℂ)) := by
    simpa [weightedKernel] using hlocal
  have hrange := Finset.add_sum_erase (crossedPoles m M)
    (fun j => incompleteResidueSummand m χ δ j / (z - (j : ℂ))) hn
  change
    dslope
        (Function.update
          (fun w : ℂ => (w - (n : ℂ)) * weightedKernel m χ δ w)
          (n : ℂ) (incompleteResidueSummand m χ δ n))
        (n : ℂ) z -
      ∑ j ∈ (crossedPoles m M).erase n,
        incompleteResidueSummand m χ δ j / (z - (j : ℂ)) =
      weightedKernel m χ δ z -
        ∑ j ∈ crossedPoles m M,
          incompleteResidueSummand m χ δ j / (z - (j : ℂ))
  rw [hlocal']
  calc
    weightedKernel m χ δ z - incompleteResidueSummand m χ δ n / (z - (n : ℂ)) -
        ∑ j ∈ (crossedPoles m M).erase n,
          incompleteResidueSummand m χ δ j / (z - (j : ℂ)) =
        weightedKernel m χ δ z -
          (incompleteResidueSummand m χ δ n / (z - (n : ℂ)) +
            ∑ j ∈ (crossedPoles m M).erase n,
              incompleteResidueSummand m χ δ j / (z - (j : ℂ))) := by ring
    _ = weightedKernel m χ δ z -
        ∑ j ∈ crossedPoles m M,
          incompleteResidueSummand m χ δ j / (z - (j : ℂ)) := by rw [hrange]

/-- In a disk of radius less than one around a crossed integer, no other
crossed integer occurs. The global patch therefore agrees there with the
analytic continuation at that pole. -/
theorem patchedRemainder_eq_local_on_ball
    (m M n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hn : n ∈ crossedPoles m M) {z : ℂ}
    (hz : dist z (n : ℂ) < 1 / 2) :
    patchedRemainder m M χ δ z = localRemainder m M χ δ n z := by
  classical
  by_cases hmem : ∃ j, j ∈ crossedPoles m M ∧ z = (j : ℂ)
  · change ∃ j, j ∈ crossedPoles m M ∧ z = (j : ℂ) at hmem
    have hspec := Classical.choose_spec hmem
    have hdist : dist ((Classical.choose hmem : ℕ) : ℂ) (n : ℂ) < 1 := by
      calc
        dist ((Classical.choose hmem : ℕ) : ℂ) (n : ℂ) = dist z (n : ℂ) := by
          rw [← hspec.2]
        _ < 1 / 2 := hz
        _ < 1 := by norm_num
    have hchoose : Classical.choose hmem = n := by
      exact natCast_eq_of_dist_lt_one hdist
    simp [patchedRemainder, hmem, hchoose]
  · have hzne : z ≠ (n : ℂ) := by
      intro heq
      apply hmem
      exact ⟨n, hn, heq⟩
    have hlocal := localRemainder_eq_unpatched_of_ne m M n hm χ δ hn hzne
    simp [patchedRemainder, hmem]
    exact hlocal.symm

/-- The patch is complex differentiable at every crossed integer. -/
theorem patchedRemainder_differentiableAt_at_pole
    (m M n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) (hn : n ∈ crossedPoles m M) :
    DifferentiableAt ℂ (patchedRemainder m M χ δ) (n : ℂ) := by
  have hlocal := localRemainder_analyticAt m M n hm χ δ hn
  have hEq : patchedRemainder m M χ δ =ᶠ[𝓝 (n : ℂ)] localRemainder m M χ δ n := by
    filter_upwards [Metric.ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with z hz
    exact patchedRemainder_eq_local_on_ball m M n hm χ δ hn hz
  exact hlocal.differentiableAt.congr_of_eventuallyEq hEq

/-- The unsubstituted remainder is differentiable away from the integer
lattice. -/
theorem unpatchedRemainder_differentiableAt_of_not_int
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) {z : ℂ}
    (hz : z ∉ Set.range (fun n : ℤ => (n : ℂ))) :
    DifferentiableAt ℂ (unpatchedRemainder m M χ δ) z := by
  have hkernel : DifferentiableAt ℂ (weightedKernel m χ δ) z := by
    exact saddleGaussian_mul_kernel_differentiableAt_of_not_int
      m hm (fun r => χ (r : ZMod m)) δ hz
  have hpart : DifferentiableAt ℂ (principalPart m M χ δ) z := by
    unfold principalPart
    apply DifferentiableAt.fun_sum
    intro n hn
    have hzn : z ≠ (n : ℂ) := by
      intro heq
      apply hz ⟨(n : ℤ), ?_⟩
      simpa using heq.symm
    have hden : z - (n : ℂ) ≠ 0 := sub_ne_zero.mpr hzn
    have hnum : DifferentiableAt ℂ
        (fun _ : ℂ => incompleteResidueSummand m χ δ n) z := by
      fun_prop
    have hdenfun : DifferentiableAt ℂ (fun w : ℂ => w - (n : ℂ)) z := by
      fun_prop
    exact hnum.div hdenfun hden
  exact hkernel.sub hpart

/-- Away from the crossed poles, the global patch agrees locally with the
unpatched remainder. -/
theorem patchedRemainder_eventuallyEq_unpatched_of_not_crossed
    (m M : ℕ) (χ : DirichletCharacter ℂ m) (δ : ℝ) {z : ℂ}
    (hz : ¬ ∃ n, n ∈ crossedPoles m M ∧ z = (n : ℂ)) :
    patchedRemainder m M χ δ =ᶠ[𝓝 z] unpatchedRemainder m M χ δ := by
  classical
  have hall : ∀ᶠ w in 𝓝 z, ∀ n ∈ crossedPoles m M, w ≠ (n : ℂ) :=
    (Finset.eventually_all (crossedPoles m M)).2 (by
      intro n hn
      exact isOpen_ne.mem_nhds (by
        intro heq
        exact hz ⟨n, hn, heq⟩))
  filter_upwards [hall] with w hw
  have hnot : ¬ ∃ n, n ∈ crossedPoles m M ∧ w = (n : ℂ) := by
    rintro ⟨n, hn, heq⟩
    exact hw n hn heq
  simp [patchedRemainder, hnot]

/-- The patched remainder is differentiable at any noninteger point. -/
theorem patchedRemainder_differentiableAt_of_not_int
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) {z : ℂ}
    (hz : z ∉ Set.range (fun n : ℤ => (n : ℂ))) :
    DifferentiableAt ℂ (patchedRemainder m M χ δ) z := by
  have hunpatch := unpatchedRemainder_differentiableAt_of_not_int
    m M hm χ δ hz
  have hnot : ¬ ∃ n, n ∈ crossedPoles m M ∧ z = (n : ℂ) := by
    rintro ⟨n, hn, heq⟩
    exact hz ⟨(n : ℤ), by simpa using heq.symm⟩
  exact hunpatch.congr_of_eventuallyEq
    (patchedRemainder_eventuallyEq_unpatched_of_not_crossed m M χ δ hnot)

/-- Every integer in the finite saddle parallelogram is one of the crossed
integers. Thus the patched remainder is differentiable throughout that
parallelogram, including the poles. -/
theorem patchedRemainder_differentiableAt_on_parallelogram
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ u θ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    DifferentiableAt ℂ (patchedRemainder m M χ δ)
      (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, θ)) := by
  classical
  let z := DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, θ)
  have hzgeom : z = DirichletHeat.C0.ContourGeometry.saddleParallelogramPoint
      m δ u θ := by
    rfl
  by_cases hcross : ∃ n, n ∈ crossedPoles m M ∧ z = (n : ℂ)
  · have hspec := Classical.choose_spec hcross
    change DifferentiableAt ℂ (patchedRemainder m M χ δ) z
    rw [hspec.2]
    exact patchedRemainder_differentiableAt_at_pole
      m M (Classical.choose hcross) hm χ δ hspec.1
  · apply patchedRemainder_differentiableAt_of_not_int m M hm χ δ
    intro hq
    obtain ⟨q, hqz⟩ := hq
    have hpoint :
        DirichletHeat.C0.ContourGeometry.saddleParallelogramPoint m δ u θ =
          (q : ℂ) := by
      calc
        _ = z := hzgeom.symm
        _ = (q : ℂ) := hqz.symm
    obtain ⟨_, hqnonneg, hqlo, hqhi⟩ :=
      DirichletHeat.C0.ContourGeometry.int_point_in_saddleParallelogram
        m M q δ u θ hm hδ₀ hδ₁ hθ₀ hθ₁ hpoint
    have hqcast : (q : ℂ) = (q.toNat : ℂ) := by
      have hqeq : q = (q.toNat : ℤ) := (Int.toNat_of_nonneg hqnonneg).symm
      exact_mod_cast hqeq
    have hzcast : z = (q.toNat : ℂ) := by
      calc
        z = (q : ℂ) := hqz.symm
        _ = (q.toNat : ℂ) := hqcast
    exact hcross ⟨q.toNat, Finset.mem_Icc.mpr ⟨hqlo, hqhi⟩, hzcast⟩

/-- Cauchy's theorem for the patched remainder on the complete finite
saddle parallelogram. -/
theorem patchedRemainder_parallelogramBoundary_eq_zero
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ R : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1) :
    ((∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (patchedRemainder m M χ δ) (u, 1)) -
        ∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (patchedRemainder m M χ δ) (u, 0)) +
      (∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (patchedRemainder m M χ δ) (R, θ)) -
        ∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (patchedRemainder m M χ δ) (-R, θ) = 0 := by
  apply DirichletHeat.C0.ParallelogramCauchy.localParallelogramBoundary_eq_zero
  intro x hx
  rcases x with ⟨u, θ⟩
  rcases hx with ⟨hu, hθ⟩
  exact patchedRemainder_differentiableAt_on_parallelogram
    m M hm χ δ u θ hδ₀ hδ₁ hθ.1 hθ.2

/-- On the finite contour boundary, the patched remainder agrees pointwise
with the original kernel minus its principal parts. The poles are strictly
inside the parallelogram on a fixed nonresonant branch. -/
theorem patchedRemainder_eq_unpatched_on_boundary
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ R u θ : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hR : 0 < R) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hside : u = -R ∨ u = R ∨ θ = 0 ∨ θ = 1) :
    patchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, θ)) =
      unpatchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, θ)) := by
  classical
  let z := DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, θ)
  have hnot : ¬ ∃ n, n ∈ crossedPoles m M ∧ z = (n : ℂ) := by
    rintro ⟨n, hn, heq⟩
    have hpoint :
        DirichletHeat.C0.ContourGeometry.saddleParallelogramPoint m δ u θ =
          (n : ℂ) := by
      simpa [z, DirichletHeat.C0.ParallelogramCauchy.pMap,
        DirichletHeat.C0.ContourGeometry.saddleParallelogramPoint] using heq
    have hne := DirichletHeat.C0.ContourGeometry.no_integer_on_saddleParallelogram_boundary
      m M n δ R hm hδ₀ hδ₁ hR hθ₀ hθ₁ hside
    exact hne hpoint
  simp [patchedRemainder, z, hnot]

/-- Replacing the patched remainder by the unpatched expression does not
change any of the four finite boundary integrals. -/
theorem patchedRemainder_boundary_eq_unpatched
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ R : ℝ) (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < M + 1)
    (hR : 0 < R) :
    ((∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (patchedRemainder m M χ δ) (u, 1)) -
        ∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (patchedRemainder m M χ δ) (u, 0)) +
      (∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (patchedRemainder m M χ δ) (R, θ)) -
        ∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (patchedRemainder m M χ δ) (-R, θ) =
    ((∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (unpatchedRemainder m M χ δ) (u, 1)) -
        ∫ u : ℝ in -R..R,
          DirichletHeat.C0.ParallelogramCauchy.pG m δ
            (unpatchedRemainder m M χ δ) (u, 0)) +
      (∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (unpatchedRemainder m M χ δ) (R, θ)) -
        ∫ θ : ℝ in 0..1,
          DirichletHeat.C0.ParallelogramCauchy.pF m δ
            (unpatchedRemainder m M χ δ) (-R, θ) := by
  have htop :
      (∫ u : ℝ in -R..R,
        DirichletHeat.C0.ParallelogramCauchy.pG m δ
          (patchedRemainder m M χ δ) (u, 1)) =
      (∫ u : ℝ in -R..R,
        DirichletHeat.C0.ParallelogramCauchy.pG m δ
          (unpatchedRemainder m M χ δ) (u, 1)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change -lineDirection * patchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, 1)) =
      -lineDirection * unpatchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, 1))
    rw [patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R u 1 hδ₀ hδ₁ hR (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr rfl)))]
  have hbottom :
      (∫ u : ℝ in -R..R,
        DirichletHeat.C0.ParallelogramCauchy.pG m δ
          (patchedRemainder m M χ δ) (u, 0)) =
      (∫ u : ℝ in -R..R,
        DirichletHeat.C0.ParallelogramCauchy.pG m δ
          (unpatchedRemainder m M χ δ) (u, 0)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change -lineDirection * patchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, 0)) =
      -lineDirection * unpatchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (u, 0))
    rw [patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R u 0 hδ₀ hδ₁ hR (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inl rfl)))]
  have hright :
      (∫ θ : ℝ in 0..1,
        DirichletHeat.C0.ParallelogramCauchy.pF m δ
          (patchedRemainder m M χ δ) (R, θ)) =
      (∫ θ : ℝ in 0..1,
        DirichletHeat.C0.ParallelogramCauchy.pF m δ
          (unpatchedRemainder m M χ δ) (R, θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa [Set.uIcc] using hθ
    change (m : ℂ) * patchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (R, θ)) =
      (m : ℂ) * unpatchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (R, θ))
    rw [patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R R θ hδ₀ hδ₁ hR hθ'.1 hθ'.2
      (Or.inr (Or.inl rfl))]
  have hleft :
      (∫ θ : ℝ in 0..1,
        DirichletHeat.C0.ParallelogramCauchy.pF m δ
          (patchedRemainder m M χ δ) (-R, θ)) =
      (∫ θ : ℝ in 0..1,
        DirichletHeat.C0.ParallelogramCauchy.pF m δ
          (unpatchedRemainder m M χ δ) (-R, θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : 0 ≤ θ ∧ θ ≤ 1 := by simpa [Set.uIcc] using hθ
    change (m : ℂ) * patchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (-R, θ)) =
      (m : ℂ) * unpatchedRemainder m M χ δ
        (DirichletHeat.C0.ParallelogramCauchy.pMap m δ (-R, θ))
    rw [patchedRemainder_eq_unpatched_on_boundary
      m M hm χ δ R (-R) θ hδ₀ hδ₁ hR hθ'.1 hθ'.2
      (Or.inl rfl)]
  rw [htop, hbottom, hright, hleft]

#print axioms patchedRemainder_parallelogramBoundary_eq_zero
#print axioms patchedRemainder_boundary_eq_unpatched

#print axioms localRemainder_analyticAt
#print axioms localRemainder_eq_unpatched_of_ne

end DirichletHeat.C0.FiniteResidueShift

end
