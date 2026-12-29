import Words
/-! The four factors can be recovered even from the unlabelled tree. -/
namespace Branch.Power

def xx (u v : Pair) := v.t * u.s
def yy (u v : Pair) := v.s * u.t
def mm (u v : Pair) := v.s * u.s
def nn (u v : Pair) := v.t * u.t

variable {u v u' v' : Pair}

lemma products (u v : Pair) : xx u v * yy u v = mm u v * nn u v := by
  unfold xx yy mm nn
  ring

lemma Fit.quad (h : Fit true u v) :
    288*(xx u v)^2 + 369*(yy u v)^2 =
      1 + 648*(nn u v)^2 + 8*(mm u v)^2 := by
  have he : relation u v := (fit_iff true h.first h.second).mp h
  unfold relation at he
  unfold xx yy mm nn
  ring_nf at he ⊢
  exact he

lemma Fit.bounds (h : Fit true u v) :
    0 < mm u v ∧ mm u v ≤ xx u v ∧ mm u v ≤ yy u v ∧
    xx u v ≤ nn u v ∧ yy u v ≤ nn u v :=
  ⟨Nat.mul_pos h.second.pos h.first.pos, Nat.mul_le_mul_right _ h.second.le,
    Nat.mul_le_mul_left _ h.first.le, Nat.mul_le_mul_left _ h.first.le,
    Nat.mul_le_mul_right _ h.second.le⟩

lemma Fit.comparable (h : Fit true u v) :
    31*(nn u v)^2 ≤ 32*(xx u v)^2 ∧ 40*(nn u v)^2 ≤ 41*(yy u v)^2 := by
  obtain ⟨_,_,_,hx,hy⟩ := h.bounds
  have := h.quad
  have := Nat.pow_le_pow_left hx 2
  have := Nat.pow_le_pow_left hy 2
  omega

lemma Fit.primitive (h : Fit true u v) : Nat.gcd u.t u.s = 1 := by
  have h₁ : Nat.gcd u.t u.s ∣ alpha true v * u.s^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) _
  have h₂ : Nat.gcd u.t u.s ∣ beta true v * u.t^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
  rw [h.eqn, add_comm] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h₂).mpr h₁)

private lemma prod_order {m n k l : ℕ}
    (hp : m*n = k*l) (hs : 648*n^2+8*m^2 = 648*l^2+8*k^2)
    (_hm : m ≤ n) (hk : k ≤ l) : n ≤ l := by
  by_contra! hn
  have e : (648*n^2+8*m^2)*n^2 = (648*l^2+8*k^2)*n^2 := by rw [hs]
  have f : m^2*n^2 = k^2*l^2 := by rw [← mul_pow, hp, mul_pow]
  have t := Nat.pow_lt_pow_left (hk.trans_lt hn) (by decide : 2 ≠ 0)
  have r := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
  have p : (648*n^2)*(n^2-l^2) > 8*k^2*(n^2-l^2) := by
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at p
  ring_nf at e f p
  omega

theorem recover (h : Fit true u v) (h' : Fit true u' v')
    (ex : xx u v = xx u' v') (ey : yy u v = yy u' v') : (u,v) = (u',v') := by
  have hp := products u v
  rw [ex,ey,products] at hp
  have hs : 648*(nn u v)^2+8*(mm u v)^2 = 648*(nn u' v')^2+8*(mm u' v')^2 := by
    have he := h.quad
    rw [ex,ey,h'.quad] at he
    omega
  obtain ⟨p,q,_,r,_⟩ := h.bounds
  obtain ⟨p',q',_,r',_⟩ := h'.bounds
  have en := le_antisymm (prod_order hp.symm hs (q.trans r) (q'.trans r'))
    (prod_order hp hs.symm (q'.trans r') (q.trans r))
  have eg := congrArg₂ Nat.gcd en ex
  unfold xx nn at eg
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,h.primitive,h'.primitive,mul_one,mul_one] at eg
  unfold xx at ex
  unfold yy at ey
  unfold nn at en
  rw [eg] at ex en
  have eus := Nat.eq_of_mul_eq_mul_left h'.second.big ex
  have eut := Nat.eq_of_mul_eq_mul_left h'.second.big en
  rw [eut] at ey
  have evs := Nat.eq_of_mul_eq_mul_right h'.first.big ey
  cases u; cases u'; cases v; cases v'; congr

abbrev Node (u v : Pair) := V (Q (xx u v)) (R (xx u v)) (S (yy u v)) 12
def graph (u v : Pair) : SimpleGraph (Node u v) := tree _ _ _ _
instance (u v : Pair) : DecidableRel (graph u v).Adj := decTree

lemma center_bound (h : Fit true u v) (w : Node u v) :
    (graph u v).degree w ≤ Q (xx u v)+2 := by
  have h₁ := h.comparable.1
  have h₂ := Nat.pow_le_pow_left h.bounds.2.2.2.2 2
  have h₃ := Nat.pow_lt_pow_left (h.bounds.1.trans_le h.bounds.2.1) (by decide : 2 ≠ 0)
  simp only [graph,deg]
  cases w <;> simp only [valency,Q,R,S] <;> omega

theorem x_le (h' : Fit true u' v') (h : Fit true u v)
    (f : graph u v ≃g graph u' v') : xx u v ≤ xx u' v' := by
  have he (w : Node u v) : (graph u' v').degree (f w) = (graph u v).degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter, Finset.card_filter]
    symm
    apply Fintype.sum_equiv f.toEquiv
    intro i
    split_ifs with p q q
    · rfl
    · exact (q (f.map_rel_iff.mpr p)).elim
    · exact (p (f.map_rel_iff.mp q)).elim
    · rfl
  have hb := center_bound h' (f V.c)
  rw [he] at hb
  have e := Qpos (h.bounds.1.trans_le h.bounds.2.1)
  simp only [graph,deg,valency,Q,R] at hb e
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)

theorem iso_recover (h : Fit true u v) (h' : Fit true u' v')
    (f : graph u v ≃g graph u' v') : (u,v) = (u',v') := by
  have ex := le_antisymm (x_le h' h f) (x_le h h' f.symm)
  apply recover h h' ex
  have e := f.card_eq
  simp only [Node, cardV, ← ex] at e
  have hx := h.bounds.1.trans_le h.bounds.2.1
  have eq := Nat.eq_of_mul_eq_mul_left (Qpos hx) (Nat.add_left_cancel e)
  have er := Nat.eq_of_mul_eq_mul_left (Rpos hx) (Nat.add_left_cancel eq)
  have hy := Spos (h.bounds.1.trans_le h.bounds.2.2.1)
  unfold S at er hy
  have es : (yy u v)^2 = (yy u' v')^2 := by omega
  nlinarith
end Branch.Power

