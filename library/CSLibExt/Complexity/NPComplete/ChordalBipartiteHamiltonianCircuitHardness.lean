/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

/-!
# SAT reduces to HAMILTONIAN CIRCUIT on chordal bipartite graphs

This module proves `satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit`: SAT has a
polynomial-time many-one reduction to HAMILTONIAN CIRCUIT restricted to chordal bipartite graphs.
The problem and its sources are described in
`CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open Equiv Function

/-! ### Tours as permutations -/

section Tour

variable {V : Type*} {σ : Perm V}

-- The sets that `σ` maps into themselves.
private def closed (σ : Perm V) : Set (Set V) := {Z | ∀ v ∈ Z, σ v ∈ Z}

-- The permutation `σ` has only one orbit.
private def Single (σ : Perm V) : Prop := ∀ Z ∈ closed σ, Z.Nonempty → Z = Set.univ

private theorem closed_pow {Z : Set V} (hZ : Z ∈ closed σ) {v : V} (hv : v ∈ Z) (k : ℕ) :
    (σ ^ k) v ∈ Z := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hZ _ ih

private theorem closed_iff [Finite V] {Z : Set V} (hZ : Z ∈ closed σ) {v : V} :
    σ v ∈ Z ↔ v ∈ Z := by
  refine ⟨fun h => ?_, hZ v⟩
  have := closed_pow hZ h (orderOf σ - 1)
  rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at this

private theorem isHamiltonian_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian ↔ ∃ σ : Perm V, (∀ v, G.Adj v (σ v)) ∧ Single σ := by
  constructor
  · intro h
    obtain ⟨c⟩ := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).mp h
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨Fintype.card V - 2, by omega⟩
    rw [hn] at c
    let e : Fin (n + 2) ≃ V := Equiv.ofBijective c
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨c.injective, by simp [hn]⟩)
    refine ⟨(e.symm.trans (Equiv.addRight 1)).trans e, fun v => ?_, fun Z hZ ⟨v, hv⟩ => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective v
      have he : G.Adj (e i) (e (i + 1)) :=
        c.toHom.map_adj (SimpleGraph.cycleGraph_adj.mpr (.inr (by simp)))
      simpa using he
    · obtain ⟨i, rfl⟩ := e.surjective v
      have key (k : ℕ) : e (i + Fin.ofNat (n + 2) k) ∈ Z := by
        induction k with
        | zero => simpa using hv
        | succ k ih =>
          have he : Fin.ofNat (n + 2) (k + 1) = Fin.ofNat (n + 2) k + 1 := by
            ext; simp [Fin.add_def]
          rw [he, ← add_assoc]
          simpa using hZ _ ih
      ext w
      obtain ⟨j, rfl⟩ := e.surjective w
      simpa using key (j - i).val
  · rintro ⟨σ, hadj, hσ⟩
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine SimpleGraph.IsHamiltonian.of_perm (σ := σ) ⟨v, (hadj v).ne', fun y _ => ?_⟩ hadj h3
    have := hσ {y | σ.SameCycle v y} (fun y hy => hy.trans ⟨1, by simp⟩) ⟨v, .refl _ _⟩
    exact (this ▸ Set.mem_univ y : y ∈ {y | σ.SameCycle v y})

-- Exchanging the images of two points in different orbits joins these orbits.
private theorem mem_of_swap [Finite V] [DecidableEq V] {a b : V} (h : ¬ σ.SameCycle a b)
    {Z : Set V} (hZ : Z ∈ closed (σ * swap a b)) (ha : a ∈ Z) : b ∈ Z := by
  by_contra hb
  have key (k : ℕ) : (σ ^ (k + 1)) b ∈ Z := by
    induction k with
    | zero => simpa using hZ a ha
    | succ k ih =>
      have := hZ _ ih
      rwa [Perm.mul_apply, swap_apply_of_ne_of_ne, ← Perm.mul_apply, ← pow_succ'] at this
      · intro e
        exact h (Perm.SameCycle.symm ⟨(k + 1 : ℕ), by rw [zpow_natCast, e]⟩)
      · intro e
        exact hb (e ▸ ih)
  have := key (orderOf σ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at this
  exact hb this

-- Points with the same neighbours may exchange their images, so if the orbits of `σ₀` are
-- connected through such pairs, then some permutation along edges has only one orbit.
private theorem exists_single [Finite V] {G : SimpleGraph V} (σ₀ : Perm V)
    (h₀ : ∀ v, G.Adj v (σ₀ v)) (twin : V → V → Prop) (hsymm : ∀ a b, twin a b → twin b a)
    (htwin : ∀ a b, twin a b → ∀ c, G.Adj a c → G.Adj b c)
    (hc : ∀ Z ∈ closed σ₀, Z.Nonempty → (∀ a ∈ Z, ∀ b, twin a b → b ∈ Z) → Z = Set.univ) :
    ∃ σ : Perm V, (∀ v, G.Adj v (σ v)) ∧ Single σ := by
  classical
  obtain ⟨σ, ⟨hσ, hle⟩, hmin⟩ := Set.exists_min_image
    {σ : Perm V | (∀ v, G.Adj v (σ v)) ∧ closed σ ⊆ closed σ₀} (fun σ => (closed σ).ncard)
    (Set.toFinite _) ⟨σ₀, h₀, le_rfl⟩
  refine ⟨σ, hσ, fun Z hZ hne => hc Z (hle hZ) hne fun a ha b hab => ?_⟩
  by_contra hb
  have hs : ¬ σ.SameCycle a b := fun h => by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact hb (closed_pow hZ ha k)
  let τ := σ * swap a b
  have hτ {v : V} (ha : v ≠ a) (hb : v ≠ b) : τ v = σ v := by
    simp [τ, swap_apply_of_ne_of_ne ha hb]
  have hsub : closed τ ⊆ closed σ := by
    intro Y hY v hv
    by_cases hva : v = a
    · subst v
      simpa [τ] using hY b (mem_of_swap hs hY hv)
    by_cases hvb : v = b
    · subst v
      simpa [τ] using hY a (mem_of_swap (fun h => hs h.symm) (by rwa [swap_comm]) hv)
    exact hτ hva hvb ▸ hY v hv
  have hlt : closed τ ⊂ closed σ := ⟨hsub, fun h =>
    hs (mem_of_swap hs (h (a := {x | σ.SameCycle a x}) fun y hy => hy.trans ⟨1, by simp⟩)
      (.refl _ _))⟩
  refine (Set.ncard_lt_ncard hlt (Set.toFinite _)).not_ge (hmin τ ⟨fun v => ?_, hsub.trans hle⟩)
  by_cases hva : v = a
  · subst v; simpa [τ] using htwin _ _ (hsymm _ _ hab) _ (hσ b)
  by_cases hvb : v = b
  · subst v; simpa [τ] using htwin _ _ hab _ (hσ a)
  exact hτ hva hvb ▸ hσ v

-- The points `a` and `b` are consecutive on the tour, in either direction.
private def Near (σ : Perm V) (a b : V) : Prop := σ a = b ∨ σ b = a

private theorem Near.symm {a b : V} (h : Near σ a b) : Near σ b a := Or.symm h

private theorem near_iff {a b : V} : Near σ a b ↔ b = σ a ∨ b = σ.symm a := by
  rw [Near, eq_comm, σ.eq_symm_apply]

private theorem near_unique {a b c d : V} (hb : Near σ a b) (hc : Near σ a c)
    (hd : Near σ a d) (h : b ≠ c) : d = b ∨ d = c := by
  rw [near_iff] at hb hc hd
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto

private theorem apply_ne_symm [Fintype V] (h3 : 3 ≤ Fintype.card V) (h1 : Single σ) (a : V) :
    σ a ≠ σ.symm a := by
  classical
  intro h
  have := h1 {a, σ a} (by rintro v (rfl | rfl) <;> simp [h]) ⟨a, by simp⟩
  have hc : Fintype.card V ≤ 2 := by
    rw [← Finset.card_univ, ← Set.toFinset_univ]
    simp only [← this]
    simpa using Finset.card_le_two
  omega

private theorem near_forced [Fintype V] (h3 : 3 ≤ Fintype.card V) (h1 : Single σ) {a b c : V}
    (h : ∀ d, Near σ a d → d = b ∨ d = c) : Near σ a b ∧ Near σ a c := by
  have h₁ := h _ (near_iff.mpr (.inl rfl))
  have h₂ := h _ (near_iff.mpr (.inr rfl))
  have h₃ := apply_ne_symm h3 h1 a
  simp only [near_iff]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp_all

end Tour

/-! ### Excluding long induced cycles -/

-- On an induced cycle, look at a row of least rank and at its neighbour of lesser rank.
private theorem not_cycleGraph_isIndContained {V : Type*} {G : SimpleGraph V} (row : V → Prop)
    (rank : V → ℕ) (hrow : ∀ a b, G.Adj a b → (row a ↔ ¬ row b))
    (hG : ∀ a b b' a', row a → G.Adj a b → G.Adj a b' → G.Adj a' b → rank a ≤ rank a' →
      rank b ≤ rank b' → G.Adj a' b') {k : ℕ} (hk : 5 ≤ k) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  classical
  rintro ⟨f⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have adj (i j : Fin (n + 2)) : G.Adj (f i) (f j) ↔ i - j = 1 ∨ j - i = 1 :=
    f.map_adj_iff.trans SimpleGraph.cycleGraph_adj
  obtain ⟨i₀, h₀⟩ : ∃ i, row (f i) := by
    by_cases h : row (f 0)
    · exact ⟨0, h⟩
    · exact ⟨1, by_contra fun h' => h ((hrow _ _ ((adj 0 1).mpr (.inr (by simp)))).mpr h')⟩
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => row (f i)).exists_min_image (rank ∘ f)
    ⟨i₀, by simpa using h₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp_apply] at hi hmin
  have v₁ : (1 : Fin (n + 2)).val = 1 := by simp
  have three : (1 + 1 + 1 : Fin (n + 2)) ≠ 1 := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_add, v₁] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 2), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have four : (-1 + -1 + -1 : Fin (n + 2)) ≠ 1 := fun h => by
    have h' : (1 + 1 + 1 + 1 : Fin (n + 2)) = 0 := by
      calc (1 + 1 + 1 + 1 : Fin (n + 2)) = 1 + 1 + 1 + (-1 + -1 + -1) := by rw [h]
        _ = 0 := by abel
    have := congrArg Fin.val h'
    simp only [Fin.val_add, v₁] at this
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 2),
      Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 2), Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have key (s : Fin (n + 2)) (hs : s = 1 ∨ s = -1) (hr : rank (f (i + s)) ≤ rank (f (i - s))) :
      False := by
    have hs' : s = 1 ∨ -s = 1 := hs.imp_right fun h => by rw [h, neg_neg]
    have h₁ : G.Adj (f i) (f (i + s)) := (adj _ _).mpr (by simpa [or_comm] using hs')
    have h₂ : G.Adj (f i) (f (i - s)) := (adj _ _).mpr (by simpa using hs')
    have h₃ : G.Adj (f (i + s + s)) (f (i + s)) := (adj _ _).mpr (by simpa using hs')
    have hr' : row (f (i + s + s)) := (hrow _ _ h₃).mpr fun h => (hrow _ _ h₁).mp hi h
    have h₄ := (adj _ _).mp (hG _ _ _ _ hi h₁ h₂ h₃ (hmin _ hr') hr)
    rw [show i + s + s - (i - s) = s + s + s by abel,
      show i - s - (i + s + s) = -s + -s + -s by abel] at h₄
    rcases hs with rfl | rfl
    · exact h₄.elim three four
    · exact h₄.elim four (by simpa using three)
  rcases le_total (rank (f (i + 1))) (rank (f (i - 1))) with h | h
  · exact key 1 (.inl rfl) h
  · exact key (-1) (.inr rfl) (by simpa [sub_eq_add_neg] using h)

/-! ### The graph -/

-- A vertex `((q, k), i)` lies on arm `q` at position `i`; position `m` is the centre of the arm.
-- It is a column if its kind `k` is even and a row if `k` is odd. The rows of kinds 1 and 5 are
-- private to their position, those of kind 7 form the path of the arm, and those of kind 3 form
-- the trunk, which all arms share. The trunk row `((q, 3), i)` has level `lam q i ≤ m`.
private abbrev Vertex (A m : ℕ) := (Fin A × Fin 8) × Fin (2 * m + 1)

-- The column of kind 0 at `i` meets the path rows from `low m i` to `high m i`: the row at `i` and
-- the next one towards the centre, but every path row of the arm if `i` is the centre.
private def low (m i : ℕ) : ℕ := if i < m then i else if i = m then 0 else i - 1
private def high (m i : ℕ) : ℕ := if i < m then i + 1 else if i = m then 2 * m else i

-- The path row at `i` has height `i + 1`, and a trunk row of level `l` has height `3 * m + 2 - l`.
-- A column meets one private row, the path rows of its arm from position `bot` on, and the trunk
-- rows, as far as their height is at most `top`. Only kinds 2 and 4 reach the trunk.
private def bot (m k i : ℕ) : ℕ := if k ≤ 2 then low m i else i
private def top (m : ℕ) (lam : ℕ → ℕ → ℕ) (q k i : ℕ) : ℕ :=
  if k = 0 then high m i + 1 else if k = 6 then i + 1 else 3 * m + 2 - lam q i

-- The edges from the column `((q, k), i)` to the row `((q', k'), i')`.
private def Link (m : ℕ) (lam : ℕ → ℕ → ℕ) (q k i q' k' i' : ℕ) : Prop :=
  k % 2 = 0 ∧ ((k' = 1 ∧ k ≤ 2 ∨ k' = 5 ∧ 4 ≤ k) ∧ q = q' ∧ i = i' ∨
    k' = 7 ∧ q = q' ∧ bot m k i ≤ i' ∧ i' < top m lam q k i ∨
    k' = 3 ∧ 3 * m + 2 - lam q' i' ≤ top m lam q k i)

private instance instDecidableLink {m : ℕ} {lam : ℕ → ℕ → ℕ} {q k i q' k' i' : ℕ} :
    Decidable (Link m lam q k i q' k' i') := by
  unfold Link; infer_instance

variable {A m : ℕ} {lam : ℕ → ℕ → ℕ}

private def Joined (lam : ℕ → ℕ → ℕ) (v w : Vertex A m) : Prop :=
  Link m lam v.1.1 v.1.2 v.2 w.1.1 w.1.2 w.2

private def graph (A m : ℕ) (lam : ℕ → ℕ → ℕ) : SimpleGraph (Vertex A m) :=
  SimpleGraph.fromRel (Joined lam)

private theorem Link.parity {q k i q' k' i' : ℕ} (h : Link m lam q k i q' k' i') :
    k % 2 = 0 ∧ k' % 2 = 1 := by
  unfold Link at h; omega

private theorem adj_iff {v w : Vertex A m} :
    (graph A m lam).Adj v w ↔ Joined lam v w ∨ Joined lam w v := by
  rw [graph, SimpleGraph.fromRel_adj, and_iff_right_of_imp]
  rintro (h | h) rfl <;> have := h.parity <;> omega

private theorem adj_row {v w : Vertex A m} (hv : v.1.2.val % 2 = 1) :
    (graph A m lam).Adj v w ↔ Joined lam w v := by
  rw [adj_iff, or_iff_right fun h => by have := h.parity; omega]

-- The height of a row, and that of the highest row met by a column.
private def rank (lam : ℕ → ℕ → ℕ) (v : Vertex A m) : ℕ :=
  if v.1.2.val = 7 then v.2 + 1 else if v.1.2.val = 3 then 3 * m + 2 - lam v.1.1 v.2
  else if v.1.2.val % 2 = 1 then 0 else top m lam v.1.1 v.1.2 v.2

private theorem no_long_induced_cycle (hlam : ∀ q i, lam q i ≤ m) {k : ℕ} (hk : 5 ≤ k) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained (graph A m lam) := by
  refine not_cycleGraph_isIndContained (fun v => v.1.2.val % 2 = 1) (rank lam) (fun a b h => ?_)
    (fun a b b' a' ha h₁ h₂ h₃ hr hr' => ?_) hk
  · rcases adj_iff.mp h with h | h <;> have := h.parity <;> omega
  have ha' : a'.1.2.val % 2 = 1 := by
    have h₁ := ((adj_row ha).mp h₁).parity
    rcases adj_iff.mp h₃ with h | h <;> have := h.parity <;> omega
  rw [adj_row ha] at h₁ h₂
  rw [adj_row ha'] at h₃ ⊢
  have e (h : b.1.2.val ≤ 2 ↔ b'.1.2.val ≤ 2) (h' : b.2.val = b'.2.val) :
      bot m b.1.2 b.2 = bot m b'.1.2 b'.2 := by simp only [bot, h, h']
  have r (v : Vertex A m) (hv : v.1.2.val % 2 = 1) :
      v.1.2.val = 7 ∧ rank lam v = v.2 + 1 ∨
      v.1.2.val = 3 ∧ 2 * m + 2 ≤ rank lam v ∧ rank lam v = 3 * m + 2 - lam v.1.1 v.2 ∨
      v.1.2.val ≠ 7 ∧ v.1.2.val ≠ 3 ∧ rank lam v = 0 := by
    have := hlam v.1.1 v.2
    unfold rank; split_ifs <;> omega
  have c (v : Vertex A m) (hv : v.1.2.val % 2 = 0) : rank lam v = top m lam v.1.1 v.1.2 v.2 := by
    unfold rank; split_ifs <;> omega
  rw [c b h₁.parity.1, c b' h₂.parity.1] at hr'
  have ra := r a ha
  have ra' := r a' ha'
  have := a.2.isLt
  have := a'.2.isLt
  clear r c hlam
  simp only [Joined, Link] at h₁ h₂ h₃ ⊢
  refine ⟨h₂.1, ?_⟩
  obtain ⟨p, h₁⟩ := h₁
  obtain ⟨p', h₂⟩ := h₂
  obtain ⟨-, h₃⟩ := h₃
  rcases ra with ⟨k, ra⟩ | ⟨k, ra⟩ | ⟨k, k₀, ra⟩ <;>
    rcases ra' with ⟨l, ra'⟩ | ⟨l, ra'⟩ | ⟨l, l₀, ra'⟩ <;>
    simp only [*, Nat.reduceEqDiff, OfNat.ofNat_ne_one, false_and, true_and, false_or, or_false,
      or_self] at h₁ h₂ h₃ ⊢ <;> omega

/-! ### From a choice of sides to a tour -/

-- On the chosen side, the positions from the centre on if `b` and those up to the centre if not,
-- each path row passes to the next column away from the centre, and the outermost one passes to the
-- column of the centre. On the other side each path row passes to its own column.
private def turn (m : ℕ) (b : Bool) : Perm (Fin (2 * m + 1)) where
  toFun i := ⟨if b then (if i.val < m then i else if i.val < 2 * m then i + 1 else m)
    else (if m < i.val then i else if i.val = 0 then m else i - 1), by split_ifs <;> omega⟩
  invFun i := ⟨if b then (if i.val < m then i else if i.val = m then 2 * m else i - 1)
    else (if m < i.val then i else if i.val = m then 0 else i + 1), by split_ifs <;> omega⟩
  left_inv i := by
    ext; dsimp only; split_ifs <;> omega
  right_inv i := by
    have := i.isLt
    ext; dsimp only; split_ifs <;> first | omega | contradiction

-- Pass through the eight kinds of a position in order, and on from its path row as `turn` says.
private def spin (a : Fin A → Bool) : Perm (Vertex A m) :=
  Equiv.prodShear ((Equiv.refl _).prodCongr (Equiv.addRight 1))
    fun p => if p.2 = 7 then turn m (a p.1) else Equiv.refl _

private theorem adj_spin (a : Fin A → Bool) (v : Vertex A m) :
    (graph A m lam).Adj v (spin a v) := by
  obtain ⟨⟨q, k⟩, i⟩ := v
  rw [adj_iff]
  have := i.isLt
  fin_cases k <;> simp [spin, Joined, Link, bot, top]
  simp only [turn, low, high, coe_fn_mk]
  split_ifs <;> omega

-- The orbits of `spin a` are connected through the trunk rows of equal level.
private theorem spin_connected (a : Fin A → Bool) (hlam : ∀ q i, lam q i ≤ m)
    (hm : ∀ q, lam q m = m)
    (ha : ∀ c < m, ∃ (q : Fin A) (i : Fin (2 * m + 1)), lam q i = c ∧
      if a q then m ≤ i.val else i.val ≤ m)
    {Z : Set (Vertex A m)} (hZ : Z ∈ closed (spin a)) (hne : Z.Nonempty)
    (ht : ∀ (q q' : Fin A) (i i' : Fin (2 * m + 1)), ((q, 3), i) ∈ Z → lam q i = lam q' i' →
      ((q', 3), i') ∈ Z) : Z = Set.univ := by
  let P (q : Fin A) (i : Fin (2 * m + 1)) : Prop := ((q, 0), i) ∈ Z
  have all (q : Fin A) (i : Fin (2 * m + 1)) (k : ℕ) (hk : k < 8) :
      ((q, ⟨k, hk⟩), i) ∈ Z ↔ P q i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih (by omega), ← closed_iff hZ (v := ((q, ⟨k, _⟩), i))]
      have h₁ : (⟨k, by omega⟩ : Fin 8) ≠ 7 := Fin.ne_of_val_ne (by simp; omega)
      have h₂ : (⟨k, by omega⟩ + 1 : Fin 8) = ⟨k + 1, hk⟩ :=
        Fin.ext (by simp [Fin.add_def]; omega)
      simp [spin, h₁, h₂]
  have move (q : Fin A) (i : Fin (2 * m + 1)) : P q (turn m (a q) i) ↔ P q i := by
    rw [← all q i 7 (by omega), ← closed_iff hZ (v := ((q, ⟨7, _⟩), i))]
    simp [spin, P]
  let o : Fin (2 * m + 1) := ⟨m, by omega⟩
  have side (q : Fin A) (i : Fin (2 * m + 1)) (hi : if a q then m ≤ i.val else i.val ≤ m) :
      P q i ↔ P q o := by
    split at hi
    · rename_i hq
      obtain ⟨d, hd⟩ : ∃ d, i.val = m + d := ⟨i - m, by omega⟩
      induction d generalizing i with
      | zero => rw [show i = o from Fin.ext hd]
      | succ d ih =>
        have := i.isLt
        rw [← ih ⟨m + d, by omega⟩ (by simp) rfl, ← move q ⟨m + d, by omega⟩,
          show turn m (a q) ⟨m + d, by omega⟩ = i by
            ext; simp only [turn, hq, coe_fn_mk, ↓reduceIte]; split_ifs <;> omega]
    · rename_i hq
      obtain ⟨d, hd⟩ : ∃ d, i.val + d = m := ⟨m - i, by omega⟩
      induction d generalizing i with
      | zero => rw [show i = o from Fin.ext hd]
      | succ d ih =>
        have := i.isLt
        rw [← ih ⟨i + 1, by omega⟩ (by simp; omega) (by simp; omega), ← move q ⟨i + 1, by omega⟩,
          show turn m (a q) ⟨i + 1, by omega⟩ = i by
            ext; simp only [turn, hq, coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> first | omega | contradiction]
  have centre (q q' : Fin A) (i i' : Fin (2 * m + 1)) (h : lam q i = lam q' i') :
      P q i ↔ P q' i' := by
    rw [← all q i 3 (by omega), ← all q' i' 3 (by omega)]
    exact ⟨fun h' => ht _ _ _ _ h' h, fun h' => ht _ _ _ _ h' h.symm⟩
  have base (q : Fin A) (i : Fin (2 * m + 1)) : ∃ q', P q i ↔ P q' o := by
    rcases (hlam q i).lt_or_eq with h | h
    · obtain ⟨q', i', he, hs⟩ := ha _ h
      exact ⟨q', (centre q q' i i' he.symm).trans (side q' i' hs)⟩
    · exact ⟨q, centre q q i o (h.trans (hm q).symm)⟩
  obtain ⟨⟨⟨q₀, k₀⟩, i₀⟩, h⟩ := hne
  obtain ⟨q₁, h₁⟩ := base q₀ i₀
  have h₂ := h₁.mp ((all _ _ _ k₀.isLt).mp h)
  ext ⟨⟨q, k⟩, i⟩
  obtain ⟨q', h'⟩ := base q i
  simpa using (all _ _ _ k.isLt).mpr
    (h'.mpr ((centre q₁ q' o o ((hm q₁).trans (hm q').symm)).mp h₂))

/-! ### From a tour to a choice of sides -/

section Decode

variable {σ : Perm (Vertex A m)} (hlam : ∀ q i, lam q i ≤ m)
  (hσ : ∀ v, (graph A m lam).Adj v (σ v))

include hσ in
private theorem near_joined {v w : Vertex A m} (h : Near σ v w) :
    Joined lam v w ∨ Joined lam w v := by
  rcases h with rfl | rfl
  · exact adj_iff.mp (hσ v)
  · exact (adj_iff.mp (hσ w)).symm

include hlam hσ in
private theorem near_same {q : Fin A} {k k₁ k₂ : Fin 8} {i : Fin (2 * m + 1)}
    (hk : k = 1 ∧ k₁ = 0 ∧ k₂ = 2 ∨ k = 5 ∧ k₁ = 4 ∧ k₂ = 6 ∨ k = 6 ∧ k₁ = 5 ∧ k₂ = 7)
    {d : Vertex A m} (h : Near σ ((q, k), i) d) : d = ((q, k₁), i) ∨ d = ((q, k₂), i) := by
  obtain ⟨⟨q', k'⟩, i'⟩ := d
  have hj := near_joined hσ h
  have hl := hlam q' i'
  have := k'.isLt
  have := i.isLt
  simp only [Joined, Link, top, Prod.mk.injEq, Fin.ext_iff] at hj ⊢
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [bot] at hj ⊢ <;> omega

include hlam hσ in
private theorem near_trunk {q : Fin A} {i : Fin (2 * m + 1)} {d : Vertex A m}
    (h : Near σ ((q, 3), i) d) : ∃ y : (Fin A × Fin (2 * m + 1)) × Bool,
      d = ((y.1.1, if y.2 then 2 else 4), y.1.2) ∧ lam y.1.1 y.1.2 ≤ lam q i := by
  obtain ⟨⟨q', k'⟩, i'⟩ := d
  have hj : k'.val % 2 = 0 ∧ 3 * m + 2 - lam q i ≤ top m lam q' k' i' := by
    simpa [Joined, Link] using near_joined hσ h
  have hh : high m i' ≤ 2 * m := by unfold high; split_ifs <;> omega
  have := hlam q i
  have := hlam q' i'
  have := i'.isLt
  have hk : (k'.val = 2 ∨ k'.val = 4) ∧ lam q' i' ≤ lam q i := by
    unfold top at hj
    split_ifs at hj <;> omega
  refine ⟨((q', i'), decide (k'.val = 2)), ?_, hk.2⟩
  rcases hk.1 with h | h <;> simp [Fin.ext_iff, h]

include hlam hσ in
private theorem near_turn {q : Fin A} {i : Fin (2 * m + 1)} {d : Vertex A m}
    (h : Near σ ((q, 0), i) d) :
    d = ((q, 1), i) ∨ ∃ j : Fin (2 * m + 1), d = ((q, 7), j) ∧ low m i ≤ j ∧ j.val ≤ high m i := by
  obtain ⟨⟨q', k'⟩, i'⟩ := d
  have hj : k'.val = 1 ∧ q = q' ∧ i = i' ∨
      k'.val = 7 ∧ q = q' ∧ low m i ≤ i' ∧ i'.val < high m i + 1 ∨
      k'.val = 3 ∧ 3 * m + 2 - lam q' i' ≤ high m i + 1 := by
    simpa [Joined, Link, top, bot, Fin.val_inj] using near_joined hσ h
  have hh : high m i ≤ 2 * m := by unfold high; split_ifs <;> omega
  have := hlam q' i'
  rcases hj with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, h₁, h₂⟩ | ⟨-, h⟩
  · exact .inl (by simp [Fin.ext_iff, hk])
  · exact .inr ⟨i', by simp [Fin.ext_iff, hk], h₁, by omega⟩
  · omega

variable (h1 : Single σ) (h3 : 3 ≤ Fintype.card (Vertex A m))

-- The private rows and the columns of kind 6 have only two neighbours, and the tour uses both.
include hlam hσ h1 h3 in
private theorem pendants (q : Fin A) (i : Fin (2 * m + 1)) :
    Near σ ((q, 0), i) ((q, 1), i) ∧ Near σ ((q, 2), i) ((q, 1), i) ∧
    Near σ ((q, 4), i) ((q, 5), i) ∧ Near σ ((q, 7), i) ((q, 6), i) := by
  have h (k k₁ k₂ : Fin 8)
      (hk : k = 1 ∧ k₁ = 0 ∧ k₂ = 2 ∨ k = 5 ∧ k₁ = 4 ∧ k₂ = 6 ∨ k = 6 ∧ k₁ = 5 ∧ k₂ = 7) :=
    near_forced h3 h1 fun _ h => near_same hlam hσ (q := q) (i := i) hk h
  exact ⟨(h 1 0 2 (by simp)).1.symm, (h 1 0 2 (by simp)).2.symm, (h 5 4 6 (by simp)).1.symm,
    (h 6 5 7 (by simp)).2.symm⟩

-- A trunk row is next to two columns of kinds 2 and 4, neither of greater level, and each such
-- column is next to at most one trunk row. By counting, it is next to one, of the same level.
include hlam hσ h1 h3 in
private theorem near_level (s : Fin A × Fin (2 * m + 1)) :
    (∀ d, Near σ ((s.1, 3), s.2) d → lam d.1.1 d.2 = lam s.1 s.2) ∧
    ∀ k : Fin 8, k = 2 ∨ k = 4 → ∃ s' : Fin A × Fin (2 * m + 1),
      Near σ ((s.1, k), s.2) ((s'.1, 3), s'.2) ∧ lam s'.1 s'.2 = lam s.1 s.2 := by
  classical
  let S := (Fin A × Fin (2 * m + 1)) × Bool
  let t (x : S) : Vertex A m := ((x.1.1, 3), x.1.2)
  let tip (x : S) : Vertex A m := ((x.1.1, if x.2 then 2 else 4), x.1.2)
  let out (x : S) : Vertex A m := if x.2 then σ (t x) else σ.symm (t x)
  have hout (x : S) : Near σ (t x) (out x) := by
    rw [near_iff]; unfold out; split_ifs <;> simp
  choose F hF hle using fun x => near_trunk hlam hσ (hout x)
  have hpriv (x : S) : ∃ d : Vertex A m, Near σ (tip x) d ∧ d.1.2 ≠ 3 := by
    obtain ⟨x, b⟩ := x
    obtain ⟨-, h₂, h₄, -⟩ := pendants hlam hσ h1 h3 x.1 x.2
    cases b
    · exact ⟨_, h₄, by simp⟩
    · exact ⟨_, h₂, by simp⟩
  have hsep (x y : S) (h : σ (t x) = σ.symm (t y)) (z : S) (hz : σ (t x) = tip z) : False := by
    obtain ⟨d, hd, hk⟩ := hpriv z
    rw [← hz, near_iff] at hd
    rcases hd with rfl | rfl
    · rw [h] at hk; simp [t] at hk
    · simp [t] at hk
  have hinj : Injective F := by
    intro x y hxy
    have he : out x = out y := by rw [hF x, hF y, hxy]
    have hx := hF x
    have hy := hF y
    obtain ⟨x, b⟩ := x
    obtain ⟨y, c⟩ := y
    cases b <;> cases c <;> simp only [out, Bool.false_eq_true, ↓reduceIte] at he hx hy
    · rw [show x = y by simpa [t, ← Prod.ext_iff] using he]
    · exact (hsep _ _ he.symm _ hy).elim
    · exact (hsep _ _ he _ hx).elim
    · rw [show x = y by simpa [t, ← Prod.ext_iff] using he]
  have hbij := Finite.injective_iff_bijective.mp hinj
  have hsum : ∑ x, lam (F x).1.1 (F x).1.2 = ∑ x : S, lam x.1.1 x.1.2 :=
    hbij.sum_comp fun x : S => lam x.1.1 x.1.2
  have heq (x : S) := (Finset.sum_eq_sum_iff_of_le fun x _ => hle x).mp hsum x (Finset.mem_univ x)
  constructor
  · intro d hd
    rcases near_iff.mp hd with rfl | rfl
    · have := hF (s, true)
      simp only [out, t, ↓reduceIte] at this
      rw [this]
      exact heq (s, true)
    · have := hF (s, false)
      simp only [out, t, Bool.false_eq_true, ↓reduceIte] at this
      rw [this]
      exact heq (s, false)
  · intro k hk
    obtain ⟨x, hx⟩ := hbij.2 (s, decide (k = 2))
    refine ⟨x.1, ?_, ?_⟩
    · have := hout x
      rw [hF x, hx] at this
      convert this.symm using 3
      rcases hk with rfl | rfl <;> simp
    · rw [← heq x, hx]

-- The tour closes position `i` of arm `q` on itself.
private def Looped (σ : Perm (Vertex A m)) (q : Fin A) (i : Fin (2 * m + 1)) : Prop :=
  Near σ ((q, 0), i) ((q, 7), i)

include hlam hσ h1 h3 in
private theorem Looped.level_eq {q : Fin A} {i : Fin (2 * m + 1)} (hl : Looped σ q i) (k : Fin 8)
    {d : Vertex A m} (h : Near σ ((q, k), i) d) : lam d.1.1 d.2 = lam q i := by
  obtain ⟨f₀, f₂, f₄, f₇⟩ := pendants hlam hσ h1 h3 q i
  obtain ⟨e₃, e₂⟩ := near_level hlam hσ h1 h3 (q, i)
  match k with
  | 0 => rcases near_unique f₀ hl h (by simp) with rfl | rfl <;> rfl
  | 1 => rcases near_same hlam hσ (k₁ := 0) (k₂ := 2) (by simp) h with rfl | rfl <;> rfl
  | 2 =>
    obtain ⟨s, hs, he⟩ := e₂ 2 (by simp)
    rcases near_unique f₂ hs h (by simp) with rfl | rfl
    · rfl
    · exact he
  | 3 => exact e₃ d h
  | 4 =>
    obtain ⟨s, hs, he⟩ := e₂ 4 (by simp)
    rcases near_unique f₄ hs h (by simp) with rfl | rfl
    · rfl
    · exact he
  | 5 => rcases near_same hlam hσ (k₁ := 4) (k₂ := 6) (by simp) h with rfl | rfl <;> rfl
  | 6 => rcases near_same hlam hσ (k₁ := 5) (k₂ := 7) (by simp) h with rfl | rfl <;> rfl
  | 7 => rcases near_unique f₇ hl.symm h (by simp) with rfl | rfl <;> rfl

include hlam hσ h1 h3 in
private theorem exists_near_of_not_looped {q : Fin A} {i : Fin (2 * m + 1)}
    (hl : ¬ Looped σ q i) : ∃ j : Fin (2 * m + 1),
      Near σ ((q, 0), i) ((q, 7), j) ∧ low m i ≤ j ∧ j.val ≤ high m i ∧ j ≠ i := by
  have key (d : Vertex A m) (hd : Near σ ((q, 0), i) d) (hne : d ≠ ((q, 1), i)) :
      ∃ j : Fin (2 * m + 1), Near σ ((q, 0), i) ((q, 7), j) ∧ low m i ≤ j ∧ j.val ≤ high m i ∧
        j ≠ i := by
    obtain rfl | ⟨j, rfl, h⟩ := near_turn hlam hσ hd
    · exact (hne rfl).elim
    · exact ⟨j, hd, h.1, h.2, fun e => hl (e ▸ hd)⟩
  by_cases h : σ ((q, 0), i) = ((q, 1), i)
  · exact key _ (near_iff.mpr (.inr rfl)) fun h' => apply_ne_symm h3 h1 _ (h.trans h'.symm)
  · exact key _ (near_iff.mpr (.inl rfl)) h

include hlam hσ h1 h3 in
private theorem row_unique {q : Fin A} {i i' j : Fin (2 * m + 1)}
    (h : Near σ ((q, 0), i) ((q, 7), j)) (h' : Near σ ((q, 0), i') ((q, 7), j)) : i = i' := by
  obtain ⟨-, -, -, f₇⟩ := pendants hlam hσ h1 h3 q j
  simpa [eq_comm] using near_unique f₇ h.symm h'.symm (by simp)

-- A position that is not looped takes the next path row towards the centre, so the position there
-- is not looped either. This goes on up to the central path row, which has room for one side only.
include hlam hσ h1 h3 in
private theorem not_looped_one_side {q : Fin A} {i i' : Fin (2 * m + 1)} (hlt : i.val < m)
    (hgt : m < i'.val) (h : ¬ Looped σ q i) (h' : ¬ Looped σ q i') : False := by
  have key (d : ℕ) : ∀ j : Fin (2 * m + 1), j.val + d + 1 = m ∨ j.val = m + d + 1 →
      ¬ Looped σ q j → ∃ l r : Fin (2 * m + 1), (l.val < m ↔ j.val < m) ∧ r.val = m ∧
        Near σ ((q, 0), l) ((q, 7), r) := by
    induction d with
    | zero =>
      intro j hj hl
      obtain ⟨r, hr, h₁, h₂, h₃⟩ := exists_near_of_not_looped hlam hσ h1 h3 hl
      have := Fin.val_ne_of_ne h₃
      refine ⟨j, r, Iff.rfl, ?_, hr⟩
      unfold low at h₁; unfold high at h₂
      split_ifs at h₁ h₂ <;> omega
    | succ d ih =>
      intro j hj hl
      obtain ⟨r, hr, h₁, h₂, h₃⟩ := exists_near_of_not_looped hlam hσ h1 h3 hl
      have := Fin.val_ne_of_ne h₃
      have hrj : r.val + d + 1 = m ∧ j.val < m ∨ r.val = m + d + 1 ∧ m < j.val := by
        unfold low at h₁; unfold high at h₂
        split_ifs at h₁ h₂ <;> omega
      obtain ⟨l, r', hl', hr'⟩ := ih r (hrj.imp And.left And.left) fun h =>
        h₃ (row_unique hlam hσ h1 h3 h hr)
      exact ⟨l, r', hl'.trans (by omega), hr'⟩
  obtain ⟨l, r, hl, hr, hn⟩ := key (m - i.val - 1) i (by omega) h
  obtain ⟨l', r', hl', hr', hn'⟩ := key (i'.val - m - 1) i' (by omega) h'
  rw [show r = r' from Fin.ext (hr.trans hr'.symm)] at hn
  have := row_unique hlam hσ h1 h3 hn hn'
  omega

end Decode

-- The graph is Hamiltonian exactly when one can choose a side of each arm, the centre included, so
-- that the chosen sides meet every level.
private theorem isHamiltonian_graph_iff (hlam : ∀ q i, lam q i ≤ m) (hm : ∀ q, lam q m = m)
    (hne : ∀ c < m, ∃ (q : Fin A) (i : Fin (2 * m + 1)), lam q i = c)
    (h3 : 3 ≤ Fintype.card (Vertex A m)) :
    (graph A m lam).IsHamiltonian ↔ ∃ a : Fin A → Bool, ∀ c < m,
      ∃ (q : Fin A) (i : Fin (2 * m + 1)), lam q i = c ∧
        if a q then m ≤ i.val else i.val ≤ m := by
  classical
  rw [isHamiltonian_iff h3]
  constructor
  · rintro ⟨σ, hσ, h1⟩
    refine ⟨fun q => decide (∀ i : Fin (2 * m + 1), i.val < m → Looped σ q i), fun c hc => ?_⟩
    by_contra! hno
    obtain ⟨q, i, hq⟩ := hne c hc
    have hZ := h1 {v | lam v.1.1 v.2 = c} ?_ ⟨((q, 0), i), hq⟩
    · have : ((q, 0), ⟨m, by omega⟩) ∈ {v : Vertex A m | lam v.1.1 v.2 = c} := hZ ▸ Set.mem_univ _
      simp only [Set.mem_ofPred_eq, hm] at this
      omega
    · rintro ⟨⟨q, k⟩, i⟩ (hv : lam q i = c)
      refine (Looped.level_eq hlam hσ h1 h3 ?_ k (near_iff.mpr (.inl rfl))).trans hv
      have h := hno q i hv
      have him : i.val ≠ m := by rintro e; rw [e, hm] at hv; omega
      by_cases ha : ∀ i : Fin (2 * m + 1), i.val < m → Looped σ q i
      · simp only [decide_eq_true_eq, ite_eq_left ha] at h
        exact ha i (by omega)
      · simp only [decide_eq_true_eq, ite_eq_right ha] at h
        push Not at ha
        obtain ⟨j, hj, hj'⟩ := ha
        by_contra hl
        exact not_looped_one_side hlam hσ h1 h3 hj (by omega) hj' hl
  · rintro ⟨a, ha⟩
    refine exists_single (spin a) (adj_spin a) (fun v w => v.1.2 = 3 ∧ w.1.2 = 3 ∧
      lam v.1.1 v.2 = lam w.1.1 w.2) (fun v w h => ⟨h.2.1, h.1, h.2.2.symm⟩) ?_ ?_
    · rintro v w ⟨hv, hw, he⟩ c hc
      rw [adj_row (by simp [hv])] at hc
      rw [adj_row (by simp [hw])]
      simpa [Joined, Link, hv, hw, he] using hc
    · exact fun Z hZ hne ht => spin_connected a hlam hm ha hZ hne fun q q' i i' h he =>
        ht _ h ((q', 3), i') ⟨rfl, rfl, he⟩

/-! ### The instance of a formula -/

open Cslib.Logic.LegacyPL
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

-- The arm of a variable: the number of literal occurrences with a smaller variable.
private def arm (φ : CNF) (x : ℕ) : ℕ := (φ.flatten.filter fun l => decide (l.1 < x)).length

private def arms (φ : CNF) : ℕ := φ.flatten.length + 1

-- Clause `c` has a literal of polarity `b` whose variable has arm `q`.
private def meets (φ : CNF) (q : ℕ) (b : Bool) (c : ℕ) : Bool :=
  ((φ.drop c).take 1).any fun C => C.any fun l => l.2 == b && decide (arm φ l.1 = q)

-- An arm has, for each clause, a position before the centre for the negative literal of its
-- variable and one after the centre for the positive literal. The level of the position is the
-- clause if this literal occurs in it, and otherwise that of the centre.
private def level (φ : CNF) (q i : ℕ) : ℕ :=
  if decide (i < φ.length) && meets φ q false i then i
  else if decide (φ.length < i) && meets φ q true (i - φ.length - 1) then i - φ.length - 1
  else φ.length

private def size (φ : CNF) : ℕ := arms φ * 8 * (2 * φ.length + 1)

-- The vertex `((q, k), i)` has number `(8 * q + k) * (2 * φ.length + 1) + i`.
private def edge (φ : CNF) (a b : ℕ) : Bool :=
  decide (Link φ.length (level φ) (a / (2 * φ.length + 1) / 8) (a / (2 * φ.length + 1) % 8)
    (a % (2 * φ.length + 1)) (b / (2 * φ.length + 1) / 8) (b / (2 * φ.length + 1) % 8)
    (b % (2 * φ.length + 1)))

private def target (φ : CNF) : HamiltonianCycleUndirectedInstance :=
  (size φ, (List.range (size φ) ×ˢ List.range (size φ)).filter fun e => edge φ e.1 e.2)

variable {φ : CNF}

private theorem mem_target {a b : ℕ} :
    (a, b) ∈ (target φ).2 ↔ a < size φ ∧ b < size φ ∧ edge φ a b := by
  simp [target, and_assoc]

private theorem target_wellFormed (φ : CNF) :
    HamiltonianCycleUndirected.WellFormed (target φ) := by
  refine ⟨by simp [target, size, arms], (List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨ha, hb, he⟩ := mem_target.mp h
  have hp := (of_decide_eq_true he).parity
  refine ⟨ha, hb, fun h' => ?_, fun h' => ?_⟩
  · dsimp only at h'; subst h'; omega
  · have := (of_decide_eq_true (mem_target.mp h').2.2).parity
    dsimp only at this; omega

private def number (φ : CNF) : Vertex (arms φ) φ.length ≃ Fin (size φ) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem number_coords (v : Vertex (arms φ) φ.length) :
    (number φ v).val / (2 * φ.length + 1) / 8 = v.1.1 ∧
    (number φ v).val / (2 * φ.length + 1) % 8 = v.1.2 ∧
    (number φ v).val % (2 * φ.length + 1) = v.2 := by
  obtain ⟨⟨q, k⟩, i⟩ := v
  have hk := k.isLt
  have hv : (number φ ((q, k), i)).val = i + (2 * φ.length + 1) * (k + 8 * q) := rfl
  have hd : (number φ ((q, k), i)).val / (2 * φ.length + 1) = k + 8 * q := by
    rw [hv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.isLt, zero_add]
  rw [hd]
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private theorem mem_target_number {v w : Vertex (arms φ) φ.length} :
    ((number φ v).val, (number φ w).val) ∈ (target φ).2 ↔ Joined (level φ) v w := by
  obtain ⟨h₁, h₂, h₃⟩ := number_coords v
  obtain ⟨h₄, h₅, h₆⟩ := number_coords w
  rw [mem_target, edge, h₁, h₂, h₃, h₄, h₅, h₆, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨(number φ v).isLt, (number φ w).isLt, h⟩⟩

private def targetIso (φ : CNF) : graph (arms φ) φ.length (level φ) ≃g Graph (target φ) where
  toEquiv := number φ
  map_rel_iff' {v w} := by
    change (SimpleGraph.fromRel _).Adj _ _ ↔ (SimpleGraph.fromRel _).Adj _ _
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
    exact and_congr (number φ).injective.ne_iff (or_congr mem_target_number mem_target_number)

private theorem meets_iff {q c : ℕ} {b : Bool} : meets φ q b c ↔
    ∃ C, φ[c]? = some C ∧ ∃ l ∈ C, l.2 = b ∧ arm φ l.1 = q := by
  rw [meets, List.take_one, List.head?_drop]
  cases φ[c]? <;> simp

private theorem level_le (φ : CNF) (q i : ℕ) : level φ q i ≤ φ.length := by
  unfold level
  split_ifs with h₁ h₂
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁; omega
  · simp only [Bool.and_eq_true, meets_iff] at h₂
    obtain ⟨-, C, hC, -⟩ := h₂
    exact (List.getElem?_eq_some_iff.mp hC).1.le
  · rfl

private theorem level_centre (φ : CNF) (q : ℕ) : level φ q φ.length = φ.length := by
  simp [level]

private theorem level_eq_iff {q i c : ℕ} (hc : c < φ.length) : level φ q i = c ↔
    (i = c ∧ meets φ q false c) ∨ (i = φ.length + 1 + c ∧ meets φ q true c) := by
  unfold level
  split_ifs with h₁ h₂ <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  · constructor
    · rintro rfl; exact .inl ⟨rfl, h₁.2⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · constructor
    · rintro rfl; exact .inr ⟨by omega, h₂.2⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · constructor
    · omega
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact (h₁ ⟨hc, h⟩).elim
      · refine (h₂ ⟨by omega, ?_⟩).elim
        rwa [show φ.length + 1 + c - φ.length - 1 = c by omega]

private theorem arm_lt (φ : CNF) (x : ℕ) : arm φ x < arms φ :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem arm_inj {l l' : ℕ × Bool} (hl : l ∈ φ.flatten) (hl' : l' ∈ φ.flatten)
    (h : arm φ l.1 = arm φ l'.1) : l.1 = l'.1 := by
  have key {a b : ℕ × Bool} (ha : a ∈ φ.flatten) (he : arm φ a.1 = arm φ b.1) : ¬ a.1 < b.1 := by
    intro hab
    have hs : (φ.flatten.filter fun l => decide (l.1 < a.1)).Sublist
        (φ.flatten.filter fun l => decide (l.1 < b.1)) :=
      List.monotone_filter_right _ fun x hx => by
        simp only [decide_eq_true_eq] at hx ⊢; omega
    have : a ∈ φ.flatten.filter fun l => decide (l.1 < a.1) := by
      rw [hs.eq_of_length he]
      simpa [hab] using ha
    simp at this
  exact le_antisymm (not_lt.mp (key hl' h.symm)) (not_lt.mp (key hl h))

private theorem level_literal {c : ℕ} {C : CNFClause} (hC : φ[c]? = some C) {l : ℕ × Bool}
    (hl : l ∈ C) : level φ (arm φ l.1) (if l.2 then φ.length + 1 + c else c) = c := by
  rw [level_eq_iff (List.getElem?_eq_some_iff.mp hC).1]
  cases hb : l.2
  · exact .inl ⟨rfl, meets_iff.mpr ⟨C, hC, l, hl, hb, rfl⟩⟩
  · exact .inr ⟨rfl, meets_iff.mpr ⟨C, hC, l, hl, hb, rfl⟩⟩

private theorem sides_iff (φ : CNF) : (∃ a : Fin (arms φ) → Bool, ∀ c < φ.length,
    ∃ (q : Fin (arms φ)) (i : Fin (2 * φ.length + 1)), level φ q i = c ∧
      if a q then φ.length ≤ i.val else i.val ≤ φ.length) ↔ ∃ g, φ.Satisfies g := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x => a ⟨arm φ x, arm_lt φ x⟩, fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨q, i, h, hs⟩ := ha c hc
    rcases (level_eq_iff hc).mp h with ⟨hi, hm⟩ | ⟨hi, hm⟩ <;>
      obtain ⟨C, hC', l, hl, hb, hq⟩ := meets_iff.mp hm <;>
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hC') <;>
      refine ⟨l, hl, ?_⟩ <;>
      rw [CNFLiteral.satisfies_def, hb, show (⟨arm φ l.1, _⟩ : Fin (arms φ)) = q from Fin.ext hq]
    · split at hs
      · omega
      · simpa using ‹¬ a q = true›
    · split at hs
      · assumption
      · omega
  · rintro ⟨g, hg⟩
    refine ⟨fun q => decide (∃ l ∈ φ.flatten, arm φ l.1 = q ∧ g l.1 = true), fun c hc => ?_⟩
    obtain ⟨l, hl, hs⟩ := hg _ (List.getElem_mem hc)
    refine ⟨⟨arm φ l.1, arm_lt φ _⟩, ⟨if l.2 then φ.length + 1 + c else c, by split <;> omega⟩,
      level_literal (List.getElem?_eq_getElem hc) hl, ?_⟩
    have hf : l ∈ φ.flatten := List.mem_flatten_of_mem (List.getElem_mem hc) hl
    have he : (∃ l' ∈ φ.flatten, arm φ l'.1 = arm φ l.1 ∧ g l'.1 = true) ↔ l.2 = true := by
      rw [← hs]
      exact ⟨fun ⟨l', h₁, h₂, h₃⟩ => arm_inj h₁ hf h₂ ▸ h₃, fun h => ⟨l, hf, rfl, h⟩⟩
    simp only [he, decide_eq_true_eq]
    split <;> omega

private theorem target_chordalBipartite (φ : CNF) : WellFormed (target φ) := by
  refine ⟨target_wellFormed φ, ?_, fun k hk h => ?_⟩
  · refine SimpleGraph.Colorable.of_hom (targetIso φ).symm.toHom ⟨SimpleGraph.Coloring.mk
      (fun v => (⟨v.1.2.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) fun {v w} hvw he => ?_⟩
    have := congrArg Fin.val he
    rcases adj_iff.mp hvw with h | h <;> have := h.parity <;> simp only at * <;> omega
  · exact no_long_induced_cycle (level_le φ) (by omega) (h.trans (targetIso φ).symm.isIndContained)

private theorem target_correct (hne : ∀ C ∈ φ, C ≠ []) :
    WellFormed (target φ) ∧ HamiltonianCycleUndirectedFeasible (target φ) ↔
      ∃ g, φ.Satisfies g := by
  have h3 : 3 ≤ size φ := by unfold size arms; nlinarith
  have hcard : Fintype.card (Vertex (arms φ) φ.length) = size φ := by simp [size]
  have hc : ∀ c < φ.length, ∃ (q : Fin (arms φ)) (i : Fin (2 * φ.length + 1)),
      level φ q i = c := fun c hc => by
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem hc))
    exact ⟨⟨arm φ l.1, arm_lt φ _⟩, ⟨if l.2 then φ.length + 1 + c else c, by split <;> omega⟩,
      level_literal (List.getElem?_eq_getElem hc) hl⟩
  have hham : (Graph (target φ)).IsHamiltonian ↔
      (graph (arms φ) φ.length (level φ)).IsHamiltonian := by
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by rw [Fintype.card_fin]; exact h3),
      SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by rw [hcard]; exact h3), hcard,
      Fintype.card_fin]
    exact (SimpleGraph.isContained_congr .refl (targetIso φ)).symm
  rw [← sides_iff, ← isHamiltonian_graph_iff (level_le φ) (level_centre φ) hc (hcard ▸ h3),
    HamiltonianCycleUndirectedFeasible, hham]
  exact ⟨fun h => h.2.2, fun h => ⟨target_chordalBipartite φ, h3, h⟩⟩

/-! ### Polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (fst snd pair const natAdd natMul natDiv natSub)

section Poly

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyFilter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if p a d then [d] else []) hh
    (PolyRaw.ite hp (PolyRaw.singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp

private theorem polyPairs {h : α → List δ} (hh : PolyRaw h) : PolyRaw fun a => h a ×ˢ h a :=
  PolyRaw.listFlatMap (f := fun a d => (h a).map (Prod.mk d)) hh
    (PolyRaw.listMap (h := fun x : α × δ => h x.1) (f := fun x => Prod.mk x.2) (fst.comp hh)
      (pair (fst.comp snd) snd))

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (pair hf hg).comp PolyRaw.natLt

private theorem polyLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) :=
  (polyLt hf (hg.comp PolyRaw.succ)).congr fun a => by simp

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp PolyRaw.natEq

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  (natSub hf (natMul hg (natDiv hf hg))).congr fun _ => (Nat.mod_eq_sub_mul_div ..).symm

private theorem polyAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∧ q a) := (PolyRaw.boolOp and hp hq).congr fun a => by simp

private theorem polyOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∨ q a) := (PolyRaw.boolOp or hp hq).congr fun a => by simp

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun b _ => !b) hp hp

private theorem polyAny {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).any (p a) :=
  (polyLt (const 0) ((polyFilter hh hp).comp PolyRaw.length)).congr fun a => by
    rw [Bool.eq_iff_iff]; simp [List.length_pos_iff_exists_mem]

private theorem polyAll {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).all (p a) :=
  (polyNot (polyAny (p := fun a d => !p a d) hh (polyNot hp))).congr fun a => by
    simp [List.all_eq_not_any_not]

private theorem polyMeets {f : α → CNF} {q c : α → ℕ} (hf : PolyRaw f) (hq : PolyRaw q) (b : Bool)
    (hc : PolyRaw c) : PolyRaw fun a => meets (f a) (q a) b (c a) := by
  refine polyAny (h := fun a => ((f a).drop (c a)).take 1)
    (p := fun a C => C.any fun l => l.2 == b && decide (arm (f a) l.1 = q a))
    ((pair hf hc).comp PolyRaw.dropTakeOne) ?_
  refine polyAny (h := fun x : α × List (ℕ × Bool) => x.2)
    (p := fun x l => l.2 == b && decide (arm (f x.1) l.1 = q x.1)) snd ?_
  refine PolyRaw.boolOp and (PolyRaw.boolOp (· == ·) (snd.comp snd) (const b))
    (polyEq ?_ ((fst.comp fst).comp hq))
  exact (polyFilter (h := fun x : (α × List (ℕ × Bool)) × ℕ × Bool => (f x.1.1).flatten)
    (p := fun x l => decide (l.1 < x.2.1)) (((fst.comp fst).comp hf).comp PolyRaw.flatten)
    (polyLt (snd.comp fst) ((fst.comp snd).comp fst))).comp PolyRaw.length

private theorem polyLevel {f : α → CNF} {q i : α → ℕ} (hf : PolyRaw f) (hq : PolyRaw q)
    (hi : PolyRaw i) : PolyRaw fun a => level (f a) (q a) (i a) := by
  have hm := hf.comp PolyRaw.length
  have hd := natSub (natSub hi hm) (const 1)
  exact PolyRaw.ite (PolyRaw.boolOp and (polyLt hi hm) (polyMeets hf hq false hi)) hi
    (PolyRaw.ite (PolyRaw.boolOp and (polyLt hm hi) (polyMeets hf hq true hd)) hd hm)

private theorem polyLink {f : α → CNF} {q k i q' k' i' : α → ℕ} (hf : PolyRaw f)
    (hq : PolyRaw q) (hk : PolyRaw k) (hi : PolyRaw i) (hq' : PolyRaw q') (hk' : PolyRaw k')
    (hi' : PolyRaw i') : PolyRaw fun a => decide (Link (f a).length (level (f a)) (q a) (k a) (i a)
      (q' a) (k' a) (i' a)) := by
  have hm := hf.comp PolyRaw.length
  have hd {q i : α → ℕ} (hq : PolyRaw q) (hi : PolyRaw i) :
      PolyRaw fun a => 3 * (f a).length + 2 - level (f a) (q a) (i a) :=
    natSub (natAdd (natMul (const 3) hm) (const 2)) (polyLevel hf hq hi)
  have hlo : PolyRaw fun a => low (f a).length (i a) :=
    (PolyRaw.ite (polyLt hi hm) hi (PolyRaw.ite (polyEq hi hm) (const 0)
      (natSub hi (const 1)))).congr fun a => by simp [low]
  have hhi : PolyRaw fun a => high (f a).length (i a) :=
    (PolyRaw.ite (polyLt hi hm) (natAdd hi (const 1)) (PolyRaw.ite (polyEq hi hm)
      (natMul (const 2) hm) hi)).congr fun a => by simp [high]
  have hb : PolyRaw fun a => bot (f a).length (k a) (i a) :=
    (PolyRaw.ite (polyLe hk (const 2)) hlo hi).congr fun a => by simp [bot]
  have ht : PolyRaw fun a => top (f a).length (level (f a)) (q a) (k a) (i a) :=
    (PolyRaw.ite (polyEq hk (const 0)) (natAdd hhi (const 1)) (PolyRaw.ite (polyEq hk (const 6))
      (natAdd hi (const 1)) (hd hq hi))).congr fun a => by simp [top]
  have kind (n : ℕ) := polyEq hk' (const n)
  exact polyAnd (polyEq (polyMod hk (const 2)) (const 0)) (polyOr
    (polyAnd (polyOr (polyAnd (kind 1) (polyLe hk (const 2)))
      (polyAnd (kind 5) (polyLe (const 4) hk))) (polyAnd (polyEq hq hq') (polyEq hi hi')))
    (polyOr (polyAnd (kind 7) (polyAnd (polyEq hq hq') (polyAnd (polyLe hb hi') (polyLt hi' ht))))
      (polyAnd (kind 3) (polyLe (hd hq' hi') ht))))

end Poly

private theorem polySize : PolyRaw size :=
  natMul (natMul (natAdd (PolyRaw.flatten.comp PolyRaw.length) (const 1)) (const 8))
    (natAdd (natMul (const 2) PolyRaw.length) (const 1))

private theorem size_le (φ : CNF) : size φ ≤ (Polynomial.C 8 * (Polynomial.X + 1) *
    (Polynomial.C 2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode φ).length := by
  have h₁ := PolyRaw.length_le_encode_list φ
  have h₂ : φ.flatten.length ≤ (bitEncode φ).length := by
    clear h₁
    induction φ with
    | nil => simp
    | cons C φ ih =>
      have := PolyRaw.length_le_encode_list C
      rw [PolyRaw.encode_cons, List.flatten_cons, List.length_append, List.length_append,
        length_delimit]
      omega
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, size, arms]
  nlinarith

private theorem polyEdge : PolyRaw fun x : CNF × (ℕ × ℕ) => edge x.1 x.2.1 x.2.2 := by
  have hN : PolyRaw fun x : CNF × (ℕ × ℕ) => 2 * x.1.length + 1 :=
    natAdd (natMul (const 2) (fst.comp PolyRaw.length)) (const 1)
  have ha : PolyRaw fun x : CNF × (ℕ × ℕ) => x.2.1 := PolyRaw.snd_fst
  have hb : PolyRaw fun x : CNF × (ℕ × ℕ) => x.2.2 := PolyRaw.snd_snd
  exact polyLink fst (natDiv (natDiv ha hN) (const 8)) (polyMod (natDiv ha hN) (const 8))
    (polyMod ha hN) (natDiv (natDiv hb hN) (const 8)) (polyMod (natDiv hb hN) (const 8))
    (polyMod hb hN)

private theorem polyTarget : PolyRaw target := by
  have hr : PolyRaw fun φ : CNF => List.range (size φ) :=
    PolyRaw.range (g := size) polySize _ size_le
  exact pair polySize (polyFilter (h := fun φ => List.range (size φ) ×ˢ List.range (size φ))
    (p := fun φ e => edge φ e.1 e.2) (polyPairs hr) polyEdge)

/-! ### The reduction -/

open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

private def check (p : MonotoneThreeSatInstance) : Bool :=
  p.2.all fun C => decide (C.length = 3) && (C.all fun l => decide (l.1 < p.1)) &&
    ((C.all fun l => l.2) || C.all fun l => !l.2)

private theorem check_iff (p : MonotoneThreeSatInstance) :
    check p ↔ MonotoneThreeSat.WellFormed p := by
  simp [check, MonotoneThreeSat.WellFormed, and_assoc]

private theorem polyCheck : PolyRaw check := by
  have hC : PolyRaw fun x : MonotoneThreeSatInstance × List (ℕ × Bool) => x.2 := snd
  refine polyAll (h := fun p : MonotoneThreeSatInstance => p.2)
    (p := fun p C => decide (C.length = 3) && (C.all fun l => decide (l.1 < p.1)) &&
      ((C.all fun l => l.2) || C.all fun l => !l.2)) snd ?_
  refine PolyRaw.boolOp and (PolyRaw.boolOp and (polyEq (hC.comp PolyRaw.length) (const 3)) ?_)
    (PolyRaw.boolOp or ?_ ?_)
  · exact polyAll (p := fun x l => decide (l.1 < x.1.1)) hC
      (polyLt (snd.comp fst) ((fst.comp fst).comp fst))
  · exact polyAll (p := fun _ l => l.2) hC (snd.comp snd)
  · exact polyAll (p := fun _ l => !l.2) hC (polyNot (snd.comp snd))

-- A malformed formula goes to a malformed graph.
private def reduce (p : MonotoneThreeSatInstance) : HamiltonianCycleUndirectedInstance :=
  if check p then target p.2 else (0, [])

private theorem reduce_correct (p : MonotoneThreeSatInstance) :
    MonotoneThreeSat.WellFormed p ∧ MonotoneThreeSatFeasible p ↔
      WellFormed (reduce p) ∧ HamiltonianCycleUndirectedFeasible (reduce p) := by
  obtain ⟨n, φ⟩ := p
  rw [← check_iff]
  unfold reduce
  split_ifs with h
  · have hw := (check_iff _).mp h
    rw [target_correct fun C hC e => by simpa [e] using (hw C hC).1]
    refine ⟨fun ⟨_, a, _, ha⟩ => ⟨_, ha⟩, fun ⟨g, hg⟩ => ⟨h, List.ofFn fun i : Fin n => g i,
      by simp, fun C hC => ?_⟩⟩
    obtain ⟨l, hl, he⟩ := hg C hC
    have hn : l.1 < n := (hw C hC).2.1 l hl
    exact ⟨l, hl, by simpa [List.getD_eq_getElem?_getD, hn] using he⟩
  · simp only [h, Bool.false_eq_true, false_and, false_iff]
    exact fun hw => absurd hw.1.1.1 (lt_irrefl 0)

/-- **SAT reduces to HAMILTONIAN CIRCUIT on chordal bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Müller (1996). -/
public theorem satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chordalBipartiteHamiltonianCircuitDec := by
  refine (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _ cook_levin_SAT_np_complete.1).trans
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (0, []) reduce),
      (PolyRaw.decodeElim ?_ ?_ (PolyRaw.ite polyCheck (snd.comp polyTarget) (const _)) _).comp
        KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  · rw [Bool.eq_iff_iff]
    cases h : bitDecode (α := MonotoneThreeSatInstance) x <;>
      simp only [monotoneThreeSatDec, h, chordalBipartiteHamiltonianCircuitDec,
        bitDecode_bitEncode, Option.elim_none, Option.elim_some, decide_eq_true_eq,
        Bool.false_eq_true, false_iff]
    · exact fun hw => absurd hw.1.1.1 (lt_irrefl 0)
    · exact reduce_correct _

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
