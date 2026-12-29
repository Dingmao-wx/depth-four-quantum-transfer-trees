import Necessary
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A quotient-space criterion for transfer between twin leaves. -/
noncomputable section
namespace Branch
open Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {G : SimpleGraph ι} [DecidableRel G.Adj]
variable {τ : ℝ} {a b : ι}

omit [DecidableEq ι] in
theorem adjSym : (normalized G)ᵀ = normalized G := by
  ext i j
  simp only [normalized, transpose_apply, of_apply, G.adj_comm (v := j), mul_comm]

omit [DecidableEq ι] in
theorem adjHerm : (normalized G).IsHermitian := by
  change (normalized G)ᴴ = normalized G
  ext i j
  by_cases hij : G.Adj i j
  · simp [normalized, hij, hij.symm, rootDeg, Complex.star_def, mul_comm]
  · have hji : ¬ G.Adj j i := fun h => hij h.symm
    simp [normalized, hij, hji]

theorem necessary_mode {d : ℂ} {v : ι → ℂ} (hab : a ≠ b)
    (hdiff : normalized G *ᵥ (basis a - basis b) = 0)
    (h : ‖walk (normalized G) τ b a‖ = 1)
    (hm : normalized G *ᵥ v = d • v) (he : v b = v a) (hn : v a ≠ 0) :
    resonant τ d := by
  have row := rowTransfer (transposeWalk G τ) (unitWalk G τ) h
  let c := -Complex.I * (τ:ℂ)
  have mode {z : ℂ} {f : ι → ℂ} (hf : normalized G *ᵥ f = z • f) :
      Complex.exp (c*(1-z)) * f a = walk (normalized G) τ b a * f b := by
    have hw : walk (normalized G) τ *ᵥ f = Complex.exp (c*(1-z)) • f := by
      apply exp_on_vector
      rw [smul_mulVec_assoc, sub_mulVec, one_mulVec, hf]
      unfold c
      module
    exact (congrFun hw a).symm.trans (row f)
  have anti := mode (z := 0) (f := basis a - basis b) (by rw [hdiff, zero_smul])
  simp [basis, Pi.single_apply, hab, hab.symm] at anti
  have e := mode hm
  rw [he, show c*(1-d) = c + τ*d*Complex.I by unfold c; ring, Complex.exp_add] at e
  have ef := mul_right_cancel₀ hn e
  unfold resonant
  apply mul_left_cancel₀ (Complex.exp_ne_zero c)
  rw [ef, mul_neg, mul_one, anti, neg_neg]

omit [DecidableEq ι] in
lemma dot_symm {M : Matrix ι ι ℂ} (hM : Mᵀ = M) (v w : ι → ℂ) :
    v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

theorem fixed_of_support {w : ι → ℂ} (h1 : resonant τ 1)
    (hs : ∀ (d : ℂ) (v : ι → ℂ), normalized G *ᵥ v = d • v →
      v ⬝ᵥ w ≠ 0 → resonant τ d) : walk (normalized G) τ *ᵥ w = w := by
  let h := adjHerm (G := G)
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let y := walk (normalized G) τ *ᵥ w - w
  have e : y ᵥ* U = 0 := by
    funext i
    let v : ι → ℂ := ⇑(h.eigenvectorBasis i)
    have ev : normalized G *ᵥ v = (h.eigenvalues i : ℂ) • v := by
      rw [Complex.coe_smul]
      exact h.mulVec_eigenvectorBasis i
    change y ⬝ᵥ (Uᵀ i) = 0
    rw [show Uᵀ i = v from h.eigenvectorUnitary_transpose_apply i, dotProduct_comm]
    unfold y
    rw [dotProduct_sub, dot_symm (transposeWalk G τ), on_mode ev h1, smul_dotProduct]
    by_cases hz : v ⬝ᵥ w = 0
    · simp [hz]
    · have hr := hs _ _ ev hz
      unfold resonant at hr
      rw [hr, neg_neg, one_smul, sub_self]
  have eu : U * (↑(star h.eigenvectorUnitary) : Matrix ι ι ℂ) = 1 :=
    unitary.coe_mul_star_self _
  apply sub_eq_zero.mp
  change y = 0
  calc
    y = y ᵥ* (U * (↑(star h.eigenvectorUnitary) : Matrix ι ι ℂ)) := by rw [eu, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, e, zero_vecMul]

variable {κ : Type} [Fintype κ]

def Mode (K : (κ → ℂ) →ₗ[ℂ] (κ → ℂ)) (d : ℂ) : Prop :=
  ∃ f, f ≠ 0 ∧ K f = d • f

omit [DecidableEq ι] in
theorem quotient_support (K : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (L : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (hL : ∀ f, normalized G *ᵥ L f = L (K f))
    (w : κ → ℂ) (d : ℂ) (v : ι → ℂ) (hv : normalized G *ᵥ v = d • v)
    (hne : v ⬝ᵥ L w ≠ 0) : Mode K d := by
  by_contra he
  let P := K - d • LinearMap.id
  have hi : Function.Injective P := by
    intro f g hfg
    by_contra hh
    have hf : P (f-g) = 0 := by rw [map_sub, hfg, sub_self]
    exact he ⟨f-g,sub_ne_zero.mpr hh,sub_eq_zero.mp hf⟩
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp hi w
  apply hne
  rw [← hf]
  change v ⬝ᵥ L (K f - d • f) = 0
  rw [map_sub, map_smul, ← hL, dotProduct_sub, dot_symm adjSym, hv, smul_dotProduct,
    dotProduct_smul, sub_self]

theorem quotient_transfer (K : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (L : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (hL : ∀ f, normalized G *ᵥ L f = L (K f))
    (hdiff : normalized G *ᵥ (basis a - basis b) = 0)
    (w : κ → ℂ) (hw : L w = basis a + basis b)
    (h1 : resonant τ 1) (hs : ∀ d, Mode K d → resonant τ d) :
    ‖walk (normalized G) τ b a‖ = 1 := by
  have sum := fixed_of_support (w := L w) (G := G) h1
    (fun d v hv he => hs d (quotient_support K L hL w d v hv he))
  rw [hw] at sum
  have diff := on_mode (M := normalized G) (d := 0) (v := basis a - basis b)
    (by rw [hdiff, zero_smul]) h1
  simp only [mul_zero, zero_mul, Complex.exp_zero, neg_smul, one_smul] at diff
  have eq : walk (normalized G) τ *ᵥ basis a = basis b := by
    apply smul_right_injective (ι → ℂ) (show (2 : ℂ) ≠ 0 by norm_num)
    change (2:ℂ) • (walk (normalized G) τ *ᵥ basis a) = (2:ℂ) • basis b
    calc
      _ = walk (normalized G) τ *ᵥ (basis a + basis b) +
          walk (normalized G) τ *ᵥ (basis a - basis b) := by rw [mulVec_add, mulVec_sub]; module
      _ = _ := by rw [sum, diff]; module
  have e := congrFun eq b
  simp [basis, mulVec_single] at e
  rw [e, norm_one]
end Branch
