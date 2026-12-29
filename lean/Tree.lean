import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-! A labelled finite simple graph and its neighborhood sums. -/
namespace Branch
open SimpleGraph

inductive V (q r s t : ℕ) where
  | a | b | c
  | x (i : Fin q)
  | y (i : Fin q) (j : Fin r)
  | z (i : Fin q) (j : Fin r) (k : Fin s)
  | w (i : Fin q) (j : Fin r) (k : Fin s) (l : Fin t)
  deriving DecidableEq

open V
variable {q r s t : ℕ}
private abbrev Labels (q r s t : ℕ) :=
  Unit ⊕ Unit ⊕ Unit ⊕ Fin q ⊕ (Fin q × Fin r) ⊕
    (Fin q × Fin r × Fin s) ⊕ (Fin q × Fin r × Fin s × Fin t)

private def label : V q r s t ≃ Labels q r s t where
  toFun
    | a => .inl ()
    | b => .inr (.inl ())
    | c => .inr (.inr (.inl ()))
    | x i => .inr (.inr (.inr (.inl i)))
    | y i j => .inr (.inr (.inr (.inr (.inl (i,j)))))
    | z i j k => .inr (.inr (.inr (.inr (.inr (.inl (i,j,k))))))
    | w i j k l => .inr (.inr (.inr (.inr (.inr (.inr (i,j,k,l))))))
  invFun
    | .inl _ => a
    | .inr (.inl _) => b
    | .inr (.inr (.inl _)) => c
    | .inr (.inr (.inr (.inl i))) => x i
    | .inr (.inr (.inr (.inr (.inl (i,j))))) => y i j
    | .inr (.inr (.inr (.inr (.inr (.inl (i,j,k)))))) => z i j k
    | .inr (.inr (.inr (.inr (.inr (.inr (i,j,k,l)))))) => w i j k l
  left_inv v := by cases v <;> rfl
  right_inv h := by rcases h with _|_|_|_|_|_|_ <;> rfl

instance : Fintype (V q r s t) := Fintype.ofEquiv _ label.symm
instance : Nonempty (V q r s t) := ⟨a⟩

theorem cardV : Fintype.card (V q r s t) = 3 + q * (1 + r * (1 + s * (1 + t))) := by
  rw [Fintype.card_congr label]
  simp [Labels]
  ring

theorem sumV {M : Type} [AddCommMonoid M] (f : V q r s t → M) :
    ∑ v, f v = f a + (f b + (f c + ((∑ i, f (x i)) + ((∑ i, ∑ j, f (y i j)) +
      ((∑ i, ∑ j, ∑ k, f (z i j k)) + (∑ i, ∑ j, ∑ k, ∑ l, f (w i j k l))))))) := by
  rw [Fintype.sum_equiv label f (fun v => f (label.symm v)) (by simp)]
  simp [Labels, Fintype.sum_sum_type, Fintype.sum_prod_type, label]

def parent : V q r s t → Option (V q r s t)
  | a | b | x _ => some c
  | c => none
  | y i _ => some (x i)
  | z i j _ => some (y i j)
  | w i j k _ => some (z i j k)

def tree (q r s t : ℕ) : SimpleGraph (V q r s t) where
  Adj u v := parent u = some v ∨ parent v = some u
  symm _ _ := Or.symm
  loopless v := by cases v <;> simp [parent]

instance decTree : DecidableRel (tree q r s t).Adj :=
  fun u v => inferInstanceAs (Decidable (parent u = some v ∨ parent v = some u))

private lemma sumIf {M I : Type} [AddCommMonoid M] [Fintype I] (p : Prop)
    [Decidable p] (f : I → M) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

def around {M : Type} [AddCommMonoid M] (f : V q r s t → M) : V q r s t → M
  | a | b => f c
  | c => f a + (f b + ∑ i, f (x i))
  | x i => f c + ∑ j, f (y i j)
  | y i j => f (x i) + ∑ k, f (z i j k)
  | z i j k => f (y i j) + ∑ l, f (w i j k l)
  | w i j k _ => f (z i j k)

theorem neighbors {M : Type} [AddCommMonoid M] (f : V q r s t → M) (u : V q r s t) :
    (∑ v, if (tree q r s t).Adj u v then f v else 0) = around f u := by
  rw [sumV]
  cases u <;> simp [tree, parent, around, ite_and, sumIf]

def valency : V q r s t → ℕ
  | a | b | w .. => 1
  | c => q+2
  | x _ => r+1
  | y .. => s+1
  | z .. => t+1

theorem deg (v : V q r s t) : (tree q r s t).degree v = valency v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    neighbors (fun _ => 1)]
  cases v <;> simp [around, valency] <;> omega

theorem isTree : (tree q r s t).IsTree := by
  have hx (i : Fin q) : (tree q r s t).Reachable (x i) c := Adj.reachable (.inl rfl)
  have hy (i : Fin q) (j : Fin r) : (tree q r s t).Reachable (y i j) c :=
    (Adj.reachable (G := tree q r s t) (v := x i) (.inl rfl)).trans (hx i)
  have hz (i : Fin q) (j : Fin r) (k : Fin s) : (tree q r s t).Reachable (z i j k) c :=
    (Adj.reachable (G := tree q r s t) (v := y i j) (.inl rfl)).trans (hy i j)
  have hc (v : V q r s t) : (tree q r s t).Reachable v c := by
    cases v with
    | c => exact Reachable.refl _
    | x i => exact hx i
    | y i j => exact hy i j
    | z i j k => exact hz i j k
    | w i j k l => exact (Adj.reachable (G := tree q r s t) (v := z i j k)
        (.inl rfl)).trans (hz i j k)
    | _ => exact Adj.reachable (.inl rfl)
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (hc u).trans (hc v).symm⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, cardV]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, ← sum_degrees_eq_twice_card_edges, sumV]
  simp [deg, valency]
  ring
end Branch
