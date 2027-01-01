/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to perfect packing by a fixed graph

Reduce exact cover by triples to exact cover by rows of a fixed width. A smallest side
separated by one vertex of a connected component determines this width. Each incidence
of a row with an element gets a copy of that side with just two possible exits.

Write the component as `A ⊕ D`, with the only edges crossing the cut incident to `p : A`.
Put `h = |A| + |D|` and take `t` least positive with `h ∣ t * |A|`. Every element gets a
clique on `A`. Each row gets a clique on `t` copies of `A`, with one private clique on `D`
per position. Each private clique sees only its two ports, in the element and in the row.
A packing assigns each element to a single position. Counting modulo `h` forces each row
to get zero or `t` assignments. This includes `|A| = 1`, when the component has no cut vertex.

The remaining components go into disjoint padding. Cancelling the same padding on both
sides of a bijective homomorphism recovers a packing by the chosen component alone.

## References

D. G. Kirkpatrick and P. Hell, *On the completeness of a generalized matching problem*,
Proceedings of the 10th Annual ACM Symposium on Theory of Computing (1978), 240–245,
doi:10.1145/800133.804353 (not read; unverified).

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), comment to problem [GT12] PARTITION INTO ISOMORPHIC
SUBGRAPHS (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

open SimpleGraph Function Fintype

private def Factor {V W : Type} (P : V → V → Prop) (R : W → W → Prop) (Q : Type) :=
  ∃ e : Q × V ≃ W, ∀ q u v, P u v → R (e (q, u)) (e (q, v))

private def Side {V : Type} (G : SimpleGraph V) (s : V → Prop) (a : V) :=
  (∃ v, s v) ∧ ¬s a ∧ ∀ u v, s u → G.Adj u v → s v ∨ v = a

open Classical in
private structure Split {V A D : Type} [Fintype V] [Fintype A] [Fintype D] (G : SimpleGraph V)
    (p : A) (e : V ≃ A ⊕ D) : Prop where
  conn : G.Connected
  pos : 0 < card D
  unequal : card A ≠ card D
  small : ∀ s a, Side G s a → card D ≤ card {v // s v}
  cut : ∀ u v d a, G.Adj u v → e u = .inr d → e v = .inl a → a = p

private theorem split_exists {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ card V) : ∃ (A D : Type) (_ : Fintype A) (_ : Fintype D) (p : A)
      (e : V ≃ A ⊕ D), Split G p e := by
  classical
  have ex : ∃ n : ℕ, ∃ (s : V → Prop) (a : V), Side G s a ∧ card {v // s v} = n := by
    obtain ⟨a, b, h⟩ :=
      Fintype.one_lt_card_iff_nontrivial.mp (show 1 < card V by omega) |>.exists_pair_ne
    exact ⟨_, (· ≠ a), a, ⟨⟨b, h.symm⟩, fun f => f rfl, fun _ v _ _ => ne_or_eq v a⟩, rfl⟩
  obtain ⟨s, a, hs, hn'⟩ := Nat.find_spec ex
  let A := {v // ¬s v}
  let D := {v // s v}
  let p : A := ⟨a, hs.2.1⟩
  have small (t b) (ht : Side G t b) : card D ≤ card {v // t v} :=
    hn'.trans_le (Nat.find_min' ex ⟨t, b, ht, rfl⟩)
  have he : card V = card D + card A := by
    simpa only [Fintype.card_sum] using (card_congr (Equiv.sumCompl s)).symm
  refine ⟨A, D, inferInstance, inferInstance, p, (Equiv.sumCompl s).symm.trans
    (Equiv.sumComm _ _), ⟨hc, card_pos_iff.mpr ?_, ?_, small, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hs.1
    exact ⟨⟨x, hx⟩⟩
  · intro h
    have hl : 1 < card A := by omega
    have := Fintype.one_lt_card_iff_nontrivial.mp hl
    obtain ⟨x, hx⟩ := exists_ne p
    have hx' : x.val ≠ a := fun heq => hx (Subtype.ext heq)
    let t := fun v => ¬s v ∧ v ≠ a
    have ht : Side G t a := by
      refine ⟨⟨x.val, x.property, hx'⟩, fun h => h.2 rfl, ?_⟩
      intro u v hu huv
      by_cases hv : v = a
      · exact .inr hv
      exact .inl ⟨fun hv' => (hs.2.2 v u hv' huv.symm).elim hu.1 hu.2, hv⟩
    let f : {v // t v} → A := fun v => ⟨v.1, v.2.1⟩
    have hf : Injective f := fun _ _ heq => Subtype.ext (congrArg (fun w : A => w.val) heq)
    have ht' : card D ≤ card {v // t v} := by
      convert small t a ht using 2
    have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) (h.trans_le ht')⟩).2
    obtain ⟨v, hv⟩ := hsur p
    exact v.2.2 (congrArg (fun w : A => w.val) hv)
  · intro u v d b huv hu hv
    have hu' : u = d.1 := by
      apply ((Equiv.sumCompl s).symm.trans (Equiv.sumComm _ _)).injective
      rw [hu]
      simp [Equiv.sumCompl_symm_apply_of_pos d.property]
    have hv' : v = b.1 := by
      apply ((Equiv.sumCompl s).symm.trans (Equiv.sumComm _ _)).injective
      rw [hv]
      simp [Equiv.sumCompl_symm_apply_of_neg b.property]
    rw [hu', hv'] at huv
    exact Subtype.ext ((hs.2.2 _ _ d.property huv).resolve_left b.property)

private theorem period {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) :
    ∃ t, 3 ≤ t ∧ ∀ k, a + d ∣ k * a ↔ t ∣ k := by
  let g := (a + d).gcd a
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ ha
  have hl : (a + d) / g * g = a + d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  let t := (a + d) / g
  have iff (k : ℕ) : a + d ∣ k * a ↔ t ∣ k := by
    have hcop : t.Coprime (a / g) := Nat.coprime_div_gcd_div_gcd hp
    rw [← show t * g = a + d from hl, ← hr, ← mul_assoc, mul_dvd_mul_iff_right hp.ne']
    exact ⟨hcop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  refine ⟨t, ?_, iff⟩
  change t * g = _ at hl
  have h₁ : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hl; omega)
  by_contra! h
  have h₂ : t ∣ 2 := by interval_cases t <;> decide
  have h₃ := (iff 2).mpr h₂
  obtain ⟨k, hk⟩ := h₃
  rcases k with _ | _ | k
  · nlinarith
  · exact hne (by nlinarith)
  · nlinarith

section Blocks

variable {V W A D Q : Type}
  {G : SimpleGraph V} {p : A} {j : V ≃ A ⊕ D} {R : W → W → Prop}
  (e : Q × V ≃ W)

private def block (e : Q × V ≃ W) (w : W) := (e.symm w).1

@[simp] private theorem block_apply (q : Q) (v : V) : block e (e (q, v)) = q := by simp [block]

private theorem hit_iff (q : Q) (w : W) : block e w = q ↔ ∃ v, e (q, v) = w := by
  constructor
  · rintro rfl
    exact ⟨(e.symm w).2, e.apply_symm_apply _⟩
  · rintro ⟨v, rfl⟩
    simp

private theorem propagate (hc : G.Connected) {s : V → Prop} {x : V} (hx : s x)
    (h : ∀ u v, s u → G.Adj u v → s v) (v : V) : s v := by
  induction (reachable_iff_reflTransGen _ _).mp (hc x v) with
  | refl => exact hx
  | tail _ huv ih => exact h _ _ ih huv

variable [Fintype V] [Fintype A] [Fintype D] (hs : Split G p j)
  (hr : ∀ q u v, G.Adj u v → R (e (q, u)) (e (q, v)))

include hs hr in
private theorem escape {T : Type} [Fintype T] (f : T → W) (hlt : card T < card V)
    (x : T) : ∃ y w, block e (f y) = block e (f x) ∧ block e w = block e (f x) ∧
      R (f y) w ∧ w ∉ Set.range f := by
  let q := block e (f x)
  obtain ⟨v, hv⟩ := (hit_iff e q (f x)).mp rfl
  by_contra! hn
  have hall : ∀ u, e (q, u) ∈ Set.range f := by
    refine propagate hs.conn (s := fun u => e (q, u) ∈ Set.range f) (x := v) ⟨x, hv.symm⟩ ?_
    rintro u w ⟨y, hy⟩ huw
    apply hn y
    · rw [hy, block_apply]
    · exact block_apply e q w
    · rw [hy]
      exact hr q _ _ huw
  choose g hg using hall
  exact hlt.not_ge (card_le_of_injective g fun u w h =>
    (Prod.mk.inj (e.injective (by rw [← hg u, ← hg w, h]))).2)

-- If two blocks meet the private clique, each uses a different exit. The part in
-- the first block is then a nonempty side separated by one vertex, hence has size
-- at least `|D|`. This leaves nothing for the second block.
include hs hr in
private theorem together {T : Type} [Fintype T] {f : T → W}
    (hlt : card T < card V) (b c : W) (hsize : card T ≤ card D)
    (hb : ∀ t w, R (f t) w → w ∉ Set.range f → w = b ∨ w = c)
    (x y : T) : block e (f x) = block e (f y) := by
  classical
  by_contra hne
  let q := block e (f x)
  obtain ⟨u, w, _, hw, hur, hwu⟩ := escape e hs hr f hlt x
  obtain ⟨v, z, _, hz, hvr, hzv⟩ := escape e hs hr f hlt y
  have hwz : w ≠ z := fun h => hne (hw.symm.trans ((congrArg (block e) h).trans hz))
  have hw' := hb u w hur hwu
  have hz' := hb v z hvr hzv
  obtain ⟨a, ha⟩ := (hit_iff e q w).mp hw
  let s := fun i => e (q, i) ∈ Set.range f
  have hside : Side G s a := by
    obtain ⟨i, hi⟩ := (hit_iff e q (f x)).mp rfl
    refine ⟨⟨i, x, hi.symm⟩, by simpa [s, ha] using hwu, ?_⟩
    rintro i k ⟨t, ht⟩ hik
    by_cases hk : s k
    · exact .inl hk
    have h := hb t _ (by rw [ht]; exact hr _ _ _ hik) hk
    have h' : e (q, k) ≠ z := by
      intro he
      exact hne ((block_apply e q k).symm.trans ((congrArg (block e) he).trans hz))
    have he : e (q, k) = w := by grind
    exact .inr (Prod.mk.inj (e.injective (he.trans ha.symm))).2
  have sub : ∀ i : {i // s i}, ∃ t : {t // t ≠ y}, f t = e (q, i.val) := by
    intro i
    obtain ⟨t, ht⟩ := i.property
    refine ⟨⟨t, ?_⟩, ht⟩
    intro he
    subst t
    exact hne ((hit_iff e q _ |>.mpr ⟨_, ht.symm⟩).symm)
  choose g hg using sub
  have hin : Injective g := fun i k hik => Subtype.ext
    (Prod.mk.inj (e.injective (by rw [← hg i, ← hg k, hik]))).2
  have hmin : card D ≤ card {i // s i} := by
    convert hs.small s a hside using 2
  exact (Fintype.card_subtype_lt (p := (· ≠ y)) (x := y) (by simp)).not_ge
    (hsize.trans (hmin.trans (Fintype.card_le_of_injective g hin)))

end Blocks

section Host

variable {V W A D Q X Y I : Type}

private abbrev Host (X Y I A D : Type) := (X × A) ⊕ (Y × I × (A ⊕ D))

private def inside (p : A) : I × (A ⊕ D) → I × (A ⊕ D) → Prop
  | (_, .inl _), (_, .inl _) => True
  | (i, .inl a), (k, .inr _) | (k, .inr _), (i, .inl a) => i = k ∧ a = p
  | (i, .inr _), (k, .inr _) => i = k

private def links (p : A) (l : Y × I → X) : Host X Y I A D → Host X Y I A D → Prop
  | .inl (x, _), .inl (x', _) => x = x'
  | .inr (y, i), .inr (y', i') => y = y' ∧ inside p i i'
  | .inl (x, a), .inr (y, i, .inr _) | .inr (y, i, .inr _), .inl (x, a) =>
      a = p ∧ l (y, i) = x
  | _, _ => False

private def Cover (l : Y × I → X) :=
  ∃ s : Y → Prop, ∀ x, ∃! k, s k.1 ∧ l k = x

variable [Fintype V] [Fintype A] [Fintype D] {G : SimpleGraph V} {p : A} {j : V ≃ A ⊕ D}
  {l : Y × I → X} (hs : Split G p j) (e : Q × V ≃ Host X Y I A D)
  (hr : ∀ q u v, G.Adj u v → links p l (e (q, u)) (e (q, v)))

include hs hr in
private theorem assignments : ∃ k : X → Y × I, (∀ x, l (k x) = x) ∧
    ∀ x d, block e (.inr ((k x).1, (k x).2, .inr d)) = block e (.inl (x, p)) := by
  have hcard : card V = card A + card D := by simpa using card_congr j
  have hd := hs.pos
  have ha : 0 < card A := card_pos_iff.mpr ⟨p⟩
  suffices ∀ x, ∃ k : Y × I, l k = x ∧
      ∀ d, block e (.inr (k.1, k.2, .inr d)) = block e (.inl (x, p)) by
    choose k hk he using this
    exact ⟨k, hk, he⟩
  intro x
  let elt : A → Host X Y I A D := fun a => .inl (x, a)
  obtain ⟨a, w, _, hw, he, hne⟩ := escape e hs hr elt (by omega) p
  rcases w with ⟨x', b⟩ | ⟨y, i, b | d⟩
  · change x = x' at he
    exact (hne ⟨b, by rw [← he]⟩).elim
  · exact False.elim he
  change a = p ∧ l (y, i) = x at he
  refine ⟨(y, i), he.2, fun d' => Eq.trans ?_ hw⟩
  let f : D → Host X Y I A D := fun d => .inr (y, i, .inr d)
  refine together e hs hr (f := f) (by omega) (elt p) (.inr (y, i, .inl p))
    le_rfl ?_ d' d
  rintro u (⟨z, b⟩ | ⟨z, k, b | b⟩) hu hnot
  · change b = p ∧ l (y, i) = z at hu
    rw [hu.1, ← hu.2, he.2]
    exact .inl rfl
  · change y = z ∧ k = i ∧ b = p at hu
    rw [← hu.1, hu.2.1, hu.2.2]
    exact .inr rfl
  · change y = z ∧ i = k at hu
    exact (hnot ⟨b, by rw [← hu.1, ← hu.2]⟩).elim

include hs hr in
private theorem same_owner (k : X → Y × I)
    (he : ∀ x d, block e (.inr ((k x).1, (k x).2, .inr d)) = block e (.inl (x, p)))
    (owner : Host X Y I A D → Y)
    (ho : ∀ x a, owner (.inl (x, a)) = (k x).1)
    (hy : ∀ y i b, owner (.inr (y, i, b)) = y)
    (q : Q) (u v : V) : owner (e (q, u)) = owner (e (q, v)) := by
  by_cases hx : ∃ x a, block e (.inl (x, a)) = q
  · obtain ⟨x, a, hq⟩ := hx
    have hcard : card V = card A + card D := by simpa using card_congr j
    have hd := hs.pos
    let elt : A → Host X Y I A D := fun a => .inl (x, a)
    have hport (b : A) : block e (elt p) = block e (elt b) := by
      obtain ⟨c, w, h, _, hu, hnot⟩ := escape e hs hr elt (by omega) b
      rcases w with ⟨z, d⟩ | ⟨y, i, d | d⟩
      · change x = z at hu
        exact (hnot ⟨d, by rw [← hu]⟩).elim
      · exact False.elim hu
      · change c = p ∧ l (y, i) = x at hu
        rwa [hu.1] at h
    have hx (b : A) : block e (elt b) = q := (hport b).symm.trans ((hport a).trans hq)
    let f : A ⊕ D → Host X Y I A D := Sum.elim elt fun d => .inr ((k x).1, (k x).2, .inr d)
    have hin : Injective f := by rintro (b | d) (c | g) <;> simp [f, elt]
    have hall (z) : ∃ v, e (q, v) = f z := by
      rw [← hit_iff]
      cases z with
      | inl b => exact hx b
      | inr d => exact (he x d).trans (hx p)
    choose g hg using hall
    have hi : Injective g := fun i j h => hin (by rw [← hg, ← hg, h])
    have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi, (card_congr j).symm⟩).2
    have heq (w) : owner (e (q, w)) = (k x).1 := by
      obtain ⟨b, rfl⟩ := hsur w
      rw [hg]
      cases b
      · exact ho _ _
      · exact hy _ _ _
    exact (heq u).trans (heq v).symm
  · have hall (w) : ∃ y i b, e (q, w) = .inr (y, i, b) := by
      rcases hh : e (q, w) with ⟨x, a⟩ | ⟨y, i, b⟩
      · exact (hx ⟨x, a, (hit_iff e q _).mpr ⟨w, hh⟩⟩).elim
      exact ⟨y, i, b, rfl⟩
    refine propagate hs.conn (s := fun w => owner (e (q, u)) = owner (e (q, w)))
      (x := u) rfl ?_ v
    intro w z hw hwz
    apply hw.trans
    obtain ⟨y, i, b, h⟩ := hall w
    obtain ⟨y', i', b', h'⟩ := hall z
    have hrel := hr q w z hwz
    rw [h, h'] at hrel
    rw [h, h', hy, hy]
    exact hrel.1

end Host

section Packing

variable {V A D X Y I Q : Type} [Fintype V] [Fintype A] [Fintype D] [Finite X]
  [Finite Y] [Fintype I] [Finite Q] {G : SimpleGraph V} {p : A} {j : V ≃ A ⊕ D}
  {l : Y × I → X} (hs : Split G p j)
  (ht : ∀ k, card A + card D ∣ k * card A ↔ card I ∣ k)

include hs ht in
private theorem cover_of_factor (hf : Factor G.Adj (links (D := D) p l) Q) : Cover l := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Q
  obtain ⟨e, hr⟩ := hf
  obtain ⟨k, hk, he⟩ := assignments hs e hr
  let owner : Host X Y I A D → Y := Sum.elim (fun u => (k u.1).1) Prod.fst
  have same := same_owner hs e hr k he owner (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hcard : card V = card A + card D := by simpa using card_congr j
  have hpos : 0 < card V := card_pos_iff.mpr hs.conn.nonempty
  obtain ⟨v⟩ := card_pos_iff.mp hpos
  let s (y : Y) := ∃ x, (k x).1 = y
  have full (y : Y) (hy : s y) (i : I) : k (l (y, i)) = (y, i) := by
    let T := {x // (k x).1 = y}
    let f : T → I := fun x => (k x.1).2
    have hi : Injective f := by
      intro x z h
      apply Subtype.ext
      exact (LeftInverse.injective hk) (Prod.ext (x.2.trans z.2.symm) h)
    -- The row owns its `t * h` vertices and the element cliques assigned to it.
    -- Its vertex count is a sum of whole blocks, so `t` divides its assignment count.
    have hdiv : card I ∣ card T := by
      rw [← ht]
      let δ (z : Y) := if z = y then 1 else (0 : ℕ)
      have hc : card A + card D ∣ ∑ w, δ (owner w) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        apply Finset.dvd_sum
        intro q _
        simp_rw [same q _ v]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]
        exact dvd_mul_right _ _
      have heq : (∑ x : X, δ (k x).1) = card T := by
        simp [T, δ, Fintype.card_subtype]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hc
      simp only [owner, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Finset.mul_sum, heq, card_prod, card_sum] at hc
      have heq' : (∑ z : Y, δ z) = 1 := by simp [δ]
      rw [heq', mul_one, mul_comm (card A)] at hc
      exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hc
    have hpos : 0 < card T := card_pos_iff.mpr (by obtain ⟨x, hx⟩ := hy; exact ⟨⟨x, hx⟩⟩)
    have hs' := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hi, le_antisymm (Fintype.card_le_of_injective f hi) (Nat.le_of_dvd hpos hdiv)⟩).2
    obtain ⟨x, hx⟩ := hs' i
    have he : k x.1 = (y, i) := Prod.ext x.2 hx
    rw [← he, hk]
  refine ⟨s, fun x => ⟨k x, ⟨⟨x, rfl⟩, hk _⟩, ?_⟩⟩
  rintro ⟨y, i⟩ ⟨hy, rfl⟩
  exact (full y hy i).symm

end Packing

section Construct

variable {V A D X Y I Q : Type} [Fintype V] [Fintype A] [Fintype D] [Fintype X]
  [Fintype Y] [Fintype I] [Fintype Q] {G : SimpleGraph V} {p : A} {j : V ≃ A ⊕ D}
  {l : Y × I → X} (hs : Split G p j)
  (ht : ∀ k, card A + card D ∣ k * card A ↔ card I ∣ k)

omit [Fintype X] [Fintype Y] [Fintype I] in
private theorem selected {s : Y → Prop} (h : ∀ x, ∃! k, s k.1 ∧ l k = x) :
    Bijective (fun z : {y // s y} × I => l (z.1, z.2)) := by
  constructor
  · rintro ⟨y, i⟩ ⟨z, k⟩ he
    have heq := (h (l (z, k))).unique (y₁ := (y.val, i)) (y₂ := (z.val, k))
      ⟨y.property, he⟩ ⟨z.property, rfl⟩
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  · intro x
    obtain ⟨⟨y, i⟩, ⟨hy, hxi⟩, _⟩ := h x
    exact ⟨(⟨y, hy⟩, i), hxi⟩

/-! Every slot normally receives one copy. For selected rows, move its `A` part
onto the corresponding element instead. The freed `A` parts in each row form a
clique of size divisible by the component size. -/

include hs ht in
private theorem factor_of_cover (hsize : card Q * card V = card (Host X Y I A D))
    (h : Cover l) : Factor G.Adj (links (D := D) p l) Q := by
  classical
  obtain ⟨s, h⟩ := h
  let S := {y // s y}
  have hcard : card V = card A + card D := by simpa using card_congr j
  have hv : 0 < card V := card_pos_iff.mpr hs.conn.nonempty
  have hX : card S * card I = card X := by
    simpa using card_congr (Equiv.ofBijective _ (selected h))
  obtain ⟨b, hb⟩ := (ht (card I)).mpr (dvd_refl _)
  let r : Fin b × V ≃ I × A := Fintype.equivOfCardEq (by
    rw [card_prod, card_prod, card_fin, hcard, hb, mul_comm])
  let B := (Y × I) ⊕ (S × Fin b)
  have hc : card B = card Q := by
    apply Nat.eq_of_mul_eq_mul_right hv
    rw [hsize, hcard]
    simp only [Host, B, card_sum, card_prod, card_fin]
    rw [← hX, mul_assoc (card S) (card I), hb]
    ring
  let q := Fintype.equivOfCardEq hc.symm
  let one (y : Y) (i : I) : A ⊕ D → Host X Y I A D := Sum.elim
    (fun a => if s y then .inl (l (y, i), a) else .inr (y, i, .inl a))
    (fun d => .inr (y, i, .inr d))
  let f : B × V → Host X Y I A D := fun z => Sum.elim
    (fun k : Y × I => one k.1 k.2 (j z.2))
    (fun k : S × Fin b => .inr (k.1.val, (r (k.2, z.2)).1, .inl (r (k.2, z.2)).2)) z.1
  have hsur : Surjective f := by
    rintro (⟨x, a⟩ | ⟨y, i, a | d⟩)
    · obtain ⟨⟨y, i⟩, ⟨hy, he⟩, _⟩ := h x
      exact ⟨(.inl (y, i), j.symm (.inl a)), by simp [f, one, hy, he]⟩
    · by_cases hy : s y
      · obtain ⟨⟨k, v⟩, hkv⟩ := r.surjective (i, a)
        exact ⟨(.inr (⟨y, hy⟩, k), v), by simp [f, hkv]⟩
      · exact ⟨(.inl (y, i), j.symm (.inl a)), by simp [f, one, hy]⟩
    · exact ⟨(.inl (y, i), j.symm (.inr d)), by simp [f, one]⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsur, by rw [card_prod, hc, hsize]⟩
  refine ⟨(Equiv.prodCongr q (Equiv.refl _)).trans (Equiv.ofBijective f hbij), ?_⟩
  intro w u v huv
  change links p l (f (q w, u)) (f (q w, v))
  rcases q w with ⟨y, i⟩ | ⟨y, k⟩
  · rcases hu : j u with a | d <;> rcases hv : j v with a' | d'
    · by_cases hy : s y <;> simp [f, one, hu, hv, hy, links, inside]
    · have ha := hs.cut _ _ _ _ huv.symm hv hu
      by_cases hy : s y <;> simp [f, one, hu, hv, hy, links, inside, ha]
    · have ha := hs.cut _ _ _ _ huv hu hv
      by_cases hy : s y <;> simp [f, one, hu, hv, hy, links, inside, ha]
    · simp [f, one, hu, hv, links, inside]
  · exact ⟨rfl, trivial⟩

end Construct

/-! ## Removing the other components

Follow the bijection through the common summand until it exits. Finiteness prevents
an input from entering a cycle. Adjacent inputs take the same number of steps since
there are no edges between summands, so the resulting bijection preserves adjacency.
-/

section Cancellation

variable {M N T : Type}

private inductive Exit (e : M ⊕ T ≃ N ⊕ T) : M ⊕ T → N → Prop
  | stop {x y} : e x = .inl y → Exit e x y
  | step {x t y} : e x = .inr t → Exit e (.inr t) y → Exit e x y

private theorem reaches [Finite T] (e : M ⊕ T ≃ N ⊕ T) (x : M) : ∃ y, Exit e (.inl x) y := by
  let S := {t : T // ¬∃ y, Exit e (.inr t) y}
  have h (a) (ha : ¬∃ y, Exit e a y) : ∃ t : S, e a = .inr t.1 := by
    rcases he : e a with y | t
    · exact (ha ⟨y, .stop he⟩).elim
    exact ⟨⟨t, fun ⟨y, hy⟩ => ha ⟨y, .step he hy⟩⟩, rfl⟩
  choose f hf using fun t : S => h (.inr t.val) t.property
  have hi : Injective f := fun t u he => Subtype.ext
    (Sum.inr.inj (e.injective (by rw [hf, hf, he])))
  by_contra hn
  obtain ⟨t, ht⟩ := h (.inl x) hn
  obtain ⟨u, rfl⟩ := (Finite.surjective_of_injective hi) t
  exact Sum.inl_ne_inr (e.injective (ht.trans (hf u).symm))

private theorem exit_unique {e : M ⊕ T ≃ N ⊕ T} {x : M ⊕ T} {y z : N}
    (hy : Exit e x y) (hz : Exit e x z) : y = z := by
  induction hy generalizing z with
  | stop h => cases hz <;> grind
  | step h _ ih =>
    cases hz with
    | stop => grind
    | step h' hz =>
      cases Sum.inr.inj (h.symm.trans h')
      exact ih hz

private theorem exit_reverse {e : M ⊕ T ≃ N ⊕ T} {x : M ⊕ T} {y : N} {m : M}
    (hy : Exit e x y) (hx : Exit e.symm (e x) m) : Exit e.symm (.inl y) m := by
  induction hy with
  | stop h => rwa [h] at hx
  | step h _ ih =>
    rw [h] at hx
    exact ih (.step (e.symm_apply_apply _) hx)

private def join (P : M → M → Prop) (S : T → T → Prop) : M ⊕ T → M ⊕ T → Prop
  | .inl x, .inl y => P x y
  | .inr x, .inr y => S x y
  | _, _ => False

private theorem cancel {P : M → M → Prop} {R : N → N → Prop} {S : T → T → Prop}
    [Finite M] [Finite N] [Finite T] (e : M ⊕ T ≃ N ⊕ T)
    (h : ∀ x y, join P S x y → join R S (e x) (e y)) :
    ∃ f : M ≃ N, ∀ x y, P x y → R (f x) (f y) := by
  let := Fintype.ofFinite M
  let := Fintype.ofFinite N
  let := Fintype.ofFinite T
  choose f hf using reaches e
  have back (x) : Exit e.symm (.inl (f x)) x := exit_reverse (hf x) (.stop (e.symm_apply_apply _))
  have hi : Injective f := by
    intro x y he
    exact exit_unique (back x) (he.symm ▸ back y)
  have hc := card_congr e
  rw [card_sum, card_sum] at hc
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by omega⟩), ?_⟩
  suffices ∀ {a b c d}, Exit e a c → Exit e b d → join P S a b → R c d from
    fun x y hxy => this (hf x) (hf y) hxy
  intro a b c d ha
  induction ha generalizing b d with
  | stop h₁ =>
    intro hb hab
    have hp := h _ _ hab
    cases hb with
    | stop h₂ => rw [h₁, h₂] at hp; exact hp
    | step h₂ _ => rw [h₁, h₂] at hp; exact False.elim hp
  | step h₁ _ ih =>
    intro hb hab
    have hp := h _ _ hab
    cases hb with
    | stop h₂ => rw [h₁, h₂] at hp; exact False.elim hp
    | step h₂ hb => rw [h₁, h₂] at hp; exact ih hb hp

end Cancellation

private def copies {U Q : Type} (P : U → U → Prop) (x y : Q × U) :=
  x.1 = y.1 ∧ P x.2 y.2

private theorem pad {M V U W Q : Type} [Finite V] [Finite U] [Finite W] [Finite Q]
    {H : M → M → Prop} {G : V → V → Prop} {P : U → U → Prop} {R : W → W → Prop}
    (j : V ⊕ U ≃ M) (hj : ∀ x y, H (j x) (j y) ↔ join G P x y) :
    Factor H (join R (copies (Q := Q) P)) Q ↔ Factor G R Q := by
  let d : (Q × V) ⊕ (Q × U) ≃ Q × M := (Equiv.prodSumDistrib Q V U).symm.trans
    (Equiv.prodCongr (Equiv.refl _) j)
  have hd (x y) : copies H (d x) (d y) ↔ join (copies G) (copies P) x y := by
    rcases x with ⟨q, u⟩ | ⟨q, u⟩ <;> rcases y with ⟨r, v⟩ | ⟨r, v⟩ <;>
      simp [d, copies, hj, join]
  constructor
  · rintro ⟨e, he⟩
    have hm (x y : Q × M) (h : copies H x y) : join R (copies P) (e x) (e y) := by
      obtain ⟨q, u⟩ := x
      obtain ⟨r, v⟩ := y
      obtain ⟨(rfl : q = r), hu⟩ := h
      exact he _ _ _ hu
    obtain ⟨f, hf⟩ := cancel (P := copies G) (R := R) (S := copies P) (d.trans e)
      (fun x y h => hm _ _ ((hd x y).mpr h))
    exact ⟨f, fun _ _ _ h => hf _ _ ⟨rfl, h⟩⟩
  · rintro ⟨f, hf⟩
    let e := Equiv.sumCongr f (Equiv.refl (Q × U))
    have he (x y) (h : join (copies G) (copies P) x y) : join R (copies P) (e x) (e y) := by
      rcases x with ⟨q, u⟩ | x <;> rcases y with ⟨r, v⟩ | y
      · obtain ⟨(rfl : q = r), hu⟩ := h
        exact hf _ _ _ hu
      · exact False.elim h
      · exact False.elim h
      · exact h
    refine ⟨d.symm.trans e, fun q u v h => he _ _ ((hd _ _).mp ?_)⟩
    rw [d.apply_symm_apply, d.apply_symm_apply]
    exact ⟨rfl, h⟩

open Cslib.Complexity.Karp (edgeGraph)
open PartitionIntoIsomorphicSubgraphs
open BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

private theorem factor_dec {m n q : ℕ} {hs es : Edges} (hv : ValidPattern m hs)
    (hw : es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (hq : 0 < q) (hn : n = q * m) (hm : 0 < m) {W : Type} {R : W → W → Prop}
    (d : W ≃ Fin n) (hd : ∀ u v, u ≠ v → ((edgeGraph n es).Adj (d u) (d v) ↔ R u v)) :
    perfectHPackingDec m hs (bitEncode (n, es)) = true ↔
      Factor (edgeGraph m hs).Adj R (Fin q) := by
  classical
  have hw' : WellFormed (withPattern m hs (n, es)) := ⟨hw, hv.1, q, hq, hn⟩
  simp only [perfectHPackingDec, bitDecode_bitEncode, decide_eq_true_eq, hw', true_and]
  constructor
  · rintro ⟨r, _, f, hf⟩
    change Fin n → Fin r at f
    change ∀ k, ∃ φ : edgeGraph m hs →g (edgeGraph n es).induce {v | f v = k},
      Bijective φ at hf
    choose φ hφ using hf
    let e : Fin r × Fin m ≃ Fin n := (Equiv.sigmaEquivProd _ _).symm.trans
      ((Equiv.sigmaCongrRight fun k => Equiv.ofBijective (φ k) (hφ k)).trans
        (Equiv.sigmaFiberEquiv f))
    have he : r * m = n := by simpa using card_congr e
    have hr := Nat.eq_of_mul_eq_mul_right hm (he.trans hn)
    subst r
    refine ⟨e.trans d.symm, fun k u v h => ?_⟩
    apply (hd _ _ (fun h' => h.ne (Prod.mk.inj ((e.trans d.symm).injective h')).2)).mp
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (φ k).map_rel h
  · rintro ⟨e, he⟩
    let b := e.trans d
    refine ⟨q, hq, fun v => (b.symm v).1, fun k => ?_⟩
    let f : Fin m → {v : Fin n // (b.symm v).1 = k} := fun u => ⟨b (k, u), by simp⟩
    refine ⟨⟨f, ?_⟩, ?_, ?_⟩
    · intro u v h
      exact (hd _ _ (fun heq => h.ne (Prod.mk.inj (e.injective heq)).2)).mpr (he k u v h)
    · exact fun u v h => (Prod.mk.inj (b.injective (congrArg Subtype.val h))).2
    · rintro ⟨v, hv⟩
      change (b.symm v).1 = k at hv
      refine ⟨(b.symm v).2, Subtype.ext ?_⟩
      change b (k, (b.symm v).2) = v
      rw [← hv]
      exact b.apply_symm_apply v

/-! ## Exact covers by lists and by indexed rows -/

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible)

private abbrev Rows := List (List ℕ)

private def Good (n t : ℕ) (C : Rows) :=
  ∀ r ∈ C, r.length = t ∧ r.Nodup ∧ ∀ x ∈ r, x < n

private def Exact (n : ℕ) (C : Rows) :=
  ∃ s : Rows, s.Sublist C ∧ ∀ x < n, ∃! r ∈ s, x ∈ r

private def Pick (n : ℕ) (C : Rows) (s : Fin C.length → Prop) :=
  ∀ x < n, ∃! y, s y ∧ x ∈ C.get y

variable {n t q : ℕ} {C : Rows}

private theorem pick_iff : Exact n C ↔ ∃ s, Pick n C s := by
  classical
  constructor
  · rintro ⟨rs, hr, h⟩
    choose f hf using fun r : {r // r ∈ rs} => List.mem_iff_get.mp (hr.subset r.property)
    refine ⟨fun y => y ∈ Set.range f, fun x hx => ?_⟩
    obtain ⟨r, ⟨hr, hx'⟩, hu⟩ := h x hx
    let y : {r // r ∈ rs} := ⟨r, hr⟩
    refine ⟨f y, ⟨⟨y, rfl⟩, by rw [hf]; exact hx'⟩, ?_⟩
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    rw [hf] at hz
    exact congrArg f (Subtype.ext (hu z ⟨z.property, hz⟩))
  · rintro ⟨s, h⟩
    let p (r : List ℕ) := ∃ i, s i ∧ C.get i = r
    refine ⟨C.filter (fun r => decide (p r)), List.filter_sublist, fun x hx => ?_⟩
    obtain ⟨i, ⟨hi, hx'⟩, hu⟩ := h x hx
    refine ⟨C.get i, ⟨List.mem_filter.mpr ⟨List.get_mem _ _, decide_eq_true ⟨i, hi, rfl⟩⟩,
      hx'⟩, ?_⟩
    rintro r ⟨hr, hxr⟩
    obtain ⟨j, hj, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
    exact congrArg C.get (hu j ⟨hj, hxr⟩)

private def label (h : Good n t C) (k : Fin C.length × Fin t) : Fin n :=
  let r := C.get k.1
  let j : Fin r.length := Fin.cast (h _ (List.get_mem _ k.1)).1.symm k.2
  ⟨r.get j, (h _ (List.get_mem _ k.1)).2.2 _ (List.get_mem _ _)⟩

private theorem pick_label (h : Good n t C) (s : Fin C.length → Prop) : Pick n C s ↔
    ∀ x, ∃! k, s k.1 ∧ label h k = x := by
  have mem (y : Fin C.length) (x : Fin n) : x.val ∈ C.get y ↔
      ∃ i, label h (y, i) = x := by
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨Fin.cast (h _ (List.get_mem _ y)).1 j, Fin.ext ?_⟩
      simpa [label] using hj
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast (h _ (List.get_mem _ y)).1.symm i, congrArg Fin.val hi⟩
  constructor
  · intro hp x
    obtain ⟨y, ⟨hy, hx⟩, hu⟩ := hp x x.isLt
    obtain ⟨i, hi⟩ := (mem y x).mp hx
    refine ⟨(y, i), ⟨hy, hi⟩, ?_⟩
    rintro ⟨z, j⟩ ⟨hz, hj⟩
    have he : z = y := hu z ⟨hz, (mem z x).mpr ⟨j, hj⟩⟩
    subst z
    have hn := (h _ (List.get_mem _ y)).2.1
    have h' := hn.get_inj_iff.mp (congrArg Fin.val (hj.trans hi.symm))
    have hj' := congrArg Fin.val h'
    exact Prod.ext rfl (Fin.ext hj')
  · intro hp x hx
    obtain ⟨⟨y, i⟩, ⟨hy, hi⟩, hu⟩ := hp ⟨x, hx⟩
    refine ⟨y, ⟨hy, (mem y ⟨x, hx⟩).mpr ⟨i, hi⟩⟩, ?_⟩
    rintro z ⟨hz, hzx⟩
    obtain ⟨j, hj⟩ := (mem z ⟨x, hx⟩).mp hzx
    exact (Prod.mk.inj (hu (z, j) ⟨hz, hj⟩)).1

open Classical in
private theorem pick_size (h : Good (3 * q) 3 C) {s} (hs : Pick (3 * q) C s) :
    card {i // s i} = q := by
  have hc := card_congr (Equiv.ofBijective _ (selected ((pick_label h s).mp hs)))
  rw [card_prod, card_fin, card_fin, mul_comm 3] at hc
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hc

private theorem small_input (h : Good (3 * q) 3 C) (hs : Exact (3 * q) C) : q ≤ C.length := by
  classical
  obtain ⟨s, hs⟩ := pick_iff.mp hs
  rw [← pick_size h hs]
  simpa using card_subtype_le s

-- A cover of `3q` elements uses exactly `q` triples. Add `q` disjoint groups of `c`
-- dummy elements and offer each triple once with each group.
private def extend (c q j : ℕ) (r : List ℕ) :=
  r ++ (List.range c).map (fun i => 3 * q + j * c + i)

private def rows (c q : ℕ) (C : Rows) :=
  C.flatMap fun r => (List.range q).map fun j => extend c q j r

private theorem mem_rows {c : ℕ} {r : List ℕ} : r ∈ rows c q C ↔
    ∃ u ∈ C, ∃ j < q, extend c q j u = r := by simp [rows]

private theorem good_rows (c : ℕ) (h : Good (3 * q) 3 C) :
    Good ((3 + c) * q) (3 + c) (rows c q C) := by
  intro r hr
  obtain ⟨u, hu, j, hj, rfl⟩ := mem_rows.mp hr
  obtain ⟨hl, hd, hb⟩ := h u hu
  refine ⟨by simp [extend, hl], hd.append (List.nodup_range.map (by
    intro i k hik
    exact Nat.add_left_cancel hik)) ?_, ?_⟩
  · intro x hx hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    have := hb _ hx
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hb _ hx).trans_le (Nat.mul_le_mul_right q (by omega))
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    nlinarith [Nat.mul_le_mul_right c hj]

private theorem exact_of_pred (p : List ℕ → Prop) (hs : ∀ r, p r → r ∈ C)
    (h : ∀ x < n, ∃! r, p r ∧ x ∈ r) : Exact n C := by
  classical
  refine ⟨C.filter (fun r => decide (p r)), List.filter_sublist, ?_⟩
  have he (r) : r ∈ C.filter (fun r => decide (p r)) ↔ p r := by
    simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_of_imp (hs r)]
  simpa only [he] using h

private theorem exact_rows (c : ℕ) (h : Good (3 * q) 3 C) :
    Exact (3 * q) C ↔ Exact ((3 + c) * q) (rows c q C) := by
  classical
  have real (r j x) (hx : x < 3 * q) : x ∈ extend c q j r ↔ x ∈ r := by
    simp only [extend, List.mem_append, List.mem_map]
    exact or_iff_left (by rintro ⟨i, _, he⟩; omega)
  constructor
  · intro he
    obtain ⟨s, hs⟩ := pick_iff.mp he
    let S := {i // s i}
    let e : S ≃ Fin q := Fintype.equivOfCardEq (by rw [card_fin]; exact pick_size h hs)
    let f (y : S) := extend c q (e y).val (C.get y.val)
    apply exact_of_pred (fun r => r ∈ Set.range f)
    · rintro _ ⟨y, rfl⟩
      exact mem_rows.mpr ⟨_, List.get_mem _ _, _, (e y).isLt, rfl⟩
    intro x hx
    by_cases hx' : x < 3 * q
    · obtain ⟨i, ⟨hi, hxi⟩, hu⟩ := hs x hx'
      let y : S := ⟨i, hi⟩
      refine ⟨f y, ⟨⟨y, rfl⟩, (real _ _ _ hx').mpr hxi⟩, ?_⟩
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      exact congrArg f (Subtype.ext (hu z ⟨z.property, (real _ _ _ hx').mp hz⟩))
    have hxq : x - 3 * q < q * c := by
      rw [add_mul, mul_comm c] at hx
      omega
    have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hxq; omega)
    let j : Fin q := ⟨(x - 3 * q) / c, (Nat.div_lt_iff_lt_mul hc).mpr hxq⟩
    let y := e.symm j
    have hy : e y = j := e.apply_symm_apply j
    refine ⟨f y, ⟨⟨y, rfl⟩, List.mem_append.mpr (.inr ?_)⟩, ?_⟩
    · refine List.mem_map.mpr ⟨(x - 3 * q) % c, List.mem_range.mpr (Nat.mod_lt _ hc), ?_⟩
      rw [hy, mul_comm j.val c, add_assoc]
      exact (congrArg (3 * q + ·) (Nat.div_add_mod (x - 3 * q) c)).trans (by omega)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    have hn : x ∉ C.get z.val := fun hmem => hx' ((h _ (List.get_mem _ _)).2.2 _ hmem)
    obtain ⟨i, hi, he⟩ := List.mem_map.mp ((List.mem_append.mp hz).resolve_left hn)
    refine congrArg f (e.injective ?_)
    rw [hy]
    apply Fin.ext
    change (e z).val = (x - 3 * q) / c
    have := List.mem_range.mp hi
    exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul (e z).val c]; omega)).symm
  · rintro ⟨s, hs, he⟩
    let p (r : List ℕ) := ∃ j < q, extend c q j r ∈ s ∧ r ∈ C
    apply exact_of_pred p (by rintro r ⟨_, _, _, hr⟩; exact hr)
    intro x hx
    obtain ⟨r, ⟨hr, hxr⟩, hu⟩ := he x (hx.trans_le (Nat.mul_le_mul_right q (by omega)))
    obtain ⟨u, huc, j, hj, rfl⟩ := mem_rows.mp (hs.subset hr)
    refine ⟨u, ⟨⟨j, hj, hr, huc⟩, (real _ _ _ hx).mp hxr⟩, ?_⟩
    rintro v ⟨⟨k, _, hv, hvc⟩, hxv⟩
    have heq := hu _ ⟨hv, (real _ _ _ hx).mpr hxv⟩
    exact (List.append_inj heq ((h _ hvc).1.trans (h _ huc).1.symm)).1

/-! ## Encoding a finite host as a simple edge list -/

private abbrev Node := ℕ × ℕ × List ℕ

private def emit (vs : List Node) (P : Node × Node → Bool) : PerfectHPackingInstance :=
  (vs.length, (((vs.zipIdx.product vs.zipIdx).filter fun e =>
    decide (e.1.2 < e.2.2) && P (e.1.1, e.2.1))).map fun e => (e.1.2, e.2.2))

private theorem emission (vs : List Node) (P : Node × Node → Bool) :
    (emit vs P).2.Nodup ∧ ∀ a b, (a, b) ∈ (emit vs P).2 ↔
      a < b ∧ ∃ (ha : a < vs.length) (hb : b < vs.length), P (vs[a], vs[b]) = true := by
  have he {x : Node × ℕ} (hx : x ∈ vs.zipIdx) := List.mem_zipIdx_iff_getElem?.mp hx
  constructor
  · have hzip : vs.zipIdx.Nodup := by
      apply List.Nodup.of_map (f := Prod.snd)
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    refine List.Nodup.map_on ?_ (List.Nodup.filter _ (hzip.product hzip))
    rintro ⟨⟨u, a⟩, ⟨v, b⟩⟩ hx ⟨⟨w, c⟩, ⟨z, d⟩⟩ hy h
    obtain ⟨hu, hv⟩ := List.mem_product.mp (List.mem_filter.mp hx).1
    obtain ⟨hw, hz⟩ := List.mem_product.mp (List.mem_filter.mp hy).1
    have := he hu
    have := he hv
    have := he hw
    have := he hz
    grind
  intro a b
  simp only [emit, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨u, i⟩, ⟨v, j⟩⟩, ⟨h, hlt, hp⟩, heq⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    change i = a at h₁
    change j = b at h₂
    subst a b
    obtain ⟨hu, hv⟩ := List.mem_product.mp h
    obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp (he hu)
    obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp (he hv)
    exact ⟨hlt, hi, hj, by rw [hi', hj']; exact hp⟩
  · rintro ⟨hlt, hi, hj, hp⟩
    exact ⟨((vs[a], a), (vs[b], b)), ⟨List.mem_product.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),
       List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)⟩, hlt, hp⟩, rfl⟩

private theorem emit_spec {m b : ℕ} {hs : Edges} {W : Type} [Fintype W]
    {R : W → W → Prop} (hv : ValidPattern m hs) (hm : 0 < m) (hb : 0 < b)
    (size : card W = b * m) (vs : List Node) (P : Node × Node → Bool)
    (f : W → Node) (hi : Injective f) (hmem : ∀ w, f w ∈ vs) (hlen : vs.length = card W)
    (hr : ∀ u v, P (f u, f v) = true ↔ R u v) (hsym : ∀ u v, R u v → R v u) :
    perfectHPackingDec m hs (bitEncode (emit vs P)) = true ↔
      Factor (edgeGraph m hs).Adj R (Fin b) := by
  choose g hg using fun w => List.mem_iff_get.mp (hmem w)
  have hgi : Injective g := fun u v h => hi (by rw [← hg, ← hg, h])
  let d := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hgi, by rw [card_fin, hlen]⟩)
  obtain ⟨hn, he⟩ := emission vs P
  refine factor_dec (es := (emit vs P).2) hv ⟨hn, ?_⟩ hb (hlen.trans size) hm d ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨hlt, ha, hb, _⟩ := (he _ _).mp hab
    exact ⟨ha, hb, hlt.ne, fun h => hlt.not_ge ((he _ _).mp h).1.le⟩
  · intro u v huv
    have hne := d.injective.ne huv
    have hget (w) : vs[(d w).val] = f w := hg w
    have hpair (x y) : ((d x).val, (d y).val) ∈ (emit vs P).2 ↔
        (d x).val < (d y).val ∧ R x y := by
      rw [he]
      simp only [hget, hr, exists_prop, Fin.isLt, true_and]
    change d u ≠ d v ∧ (((d u).val, (d v).val) ∈ (emit vs P).2 ∨
      ((d v).val, (d u).val) ∈ (emit vs P).2) ↔ _
    rw [and_iff_right hne, hpair, hpair, show R v u ↔ R u v from ⟨hsym _ _, hsym _ _⟩,
      ← or_and_right]
    exact and_iff_right (lt_or_gt_of_ne (fun h => hne (Fin.ext h)))

noncomputable section

private abbrev Slot (A D : Type) (t : ℕ) := Fin t × (A ⊕ D)
private abbrev Tag (A D U : Type) (t : ℕ) := A ⊕ Slot A D t ⊕ U
private abbrev World (A D U : Type) (n t b : ℕ) (C : Rows) :=
  Host (Fin n) (Fin C.length) (Fin t) A D ⊕ (Fin b × U)

variable {A D U : Type} {b : ℕ}

private def code {Z : Type} [Fintype Z] (z : Z) : ℕ := (equivFin Z z).val

private theorem code_inj {Z : Type} [Fintype Z] : Injective (code (Z := Z)) :=
  fun _ _ h => (equivFin Z).injective (Fin.ext h)

private def node [Fintype A] [Fintype D] [Fintype U] : World A D U n t b C → Node
  | .inl (.inl (x, a)) => (x, code (.inl a : Tag A D U t), [])
  | .inl (.inr (y, i)) => (y, code (.inr (.inl i) : Tag A D U t), C.get y)
  | .inr (z, u) => (z, code (.inr (.inr u) : Tag A D U t), [])

private def tags {Z T : Type} [Fintype Z] [Fintype T] (g : T → Z) :=
  (Finset.univ.toList : List T).map fun x => code (g x)

private def group (keys : List ℕ) (i : ℕ) (r : List ℕ) : List Node :=
  keys.map fun k => (i, k, r)

private def nodes (A D U : Type) [Fintype A] [Fintype D] [Fintype U] (n t b : ℕ) (C : Rows) :=
  ((List.range n).flatMap fun x => group (tags (Sum.inl : A → Tag A D U t)) x []) ++
  (C.zipIdx.flatMap fun y => group (tags (fun k : Slot A D t =>
    (.inr (.inl k) : Tag A D U t))) y.2 y.1) ++
  ((List.range b).flatMap fun z => group (tags (fun u : U => (.inr (.inr u) : Tag A D U t))) z [])

private theorem group_length {B T Z : Type} [Fintype T] [Fintype Z] (l : List B) (g : T → Z)
    (i : B → ℕ) (r : B → List ℕ) :
    (l.flatMap fun x => group (tags g) (i x) (r x)).length = l.length * card T := by
  induction l with
  | nil => simp
  | cons h l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [group, tags, Nat.succ_mul, add_comm]

section
variable [Fintype A] [Fintype D] [Fintype U]

private theorem node_inj : Injective (node (A := A) (D := D) (U := U) (n := n) (t := t)
    (b := b) (C := C)) := by
  rintro ((⟨x, a⟩ | ⟨y, s⟩) | ⟨z, u⟩) ((⟨x', a'⟩ | ⟨y', s'⟩) | ⟨z', u'⟩) <;>
    simp [node, code_inj.eq_iff, Fin.val_inj]
  grind

private theorem node_mem (w : World A D U n t b C) : node w ∈ nodes A D U n t b C := by
  simp only [nodes, List.mem_append, List.mem_flatMap, List.mem_range]
  rcases w with ((⟨x, a⟩ | ⟨y, s⟩) | ⟨z, u⟩)
  · exact .inl (.inl ⟨_, x.isLt, by simp [node, group, tags, code_inj.eq_iff]⟩)
  · exact .inl (.inr ⟨(C.get y, y.val), List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem y.isLt), by simp [node, group, tags, code_inj.eq_iff]⟩)
  · exact .inr ⟨_, z.isLt, by simp [node, group, tags, code_inj.eq_iff]⟩

private theorem node_length : (nodes A D U n t b C).length = card (World A D U n t b C) := by
  simp only [nodes, List.length_append, group_length, List.length_range, List.length_zipIdx,
    World, Host, Slot, card_sum, card_prod, card_fin]

end

private def rule (p : A) (P : U → U → Prop) (z w : Tag A D U t) (x : Node × Node) : Prop :=
  match z, w with
  | .inl _, .inl _ => x.1.1 = x.2.1
  | .inr (.inl i), .inr (.inl j) => x.1.1 = x.2.1 ∧ inside p i j
  | .inr (.inr u), .inr (.inr v) => x.1.1 = x.2.1 ∧ P u v
  | .inl a, .inr (.inl (i, .inr _)) => a = p ∧ x.1.1 ∈ (x.2.2.2.drop i.val).take 1
  | .inr (.inl (i, .inr _)), .inl a => a = p ∧ x.2.1 ∈ (x.1.2.2.drop i.val).take 1
  | _, _ => False

private def relates (p : A) (P : U → U → Prop) (h : Good n t C) :
    World A D U n t b C → World A D U n t b C → Prop := join (links p (label h)) (copies P)

private theorem relates_symm (p : A) (P : U → U → Prop) (hP : ∀ u v, P u v → P v u)
    (h : Good n t C) (x y : World A D U n t b C) : relates p P h x y → relates p P h y x := by
  rcases x with ((⟨x, a⟩ | ⟨r, i, s | d⟩) | ⟨z, u⟩) <;>
    rcases y with ((⟨x', a'⟩ | ⟨y', i', s' | d'⟩) | ⟨z', u'⟩) <;>
    simp [relates, join, links, copies, inside] <;> grind

private theorem rule_spec [Fintype A] [Fintype D] [Fintype U] (p : A) (P : U → U → Prop)
    (F : Node × Node → Bool) (hf : ∀ (z w : Tag A D U t) (x : Node × Node),
      x.1.2.1 = code z → x.2.2.1 = code w → (F x = true ↔ rule p P z w x))
    (h : Good n t C) (x y : World A D U n t b C) :
    F (node x, node y) = true ↔ relates p P h x y := by
  have drop (z : Fin C.length) (i : Fin t) (a : Fin n) :
      a.val ∈ ((C.get z).drop i.val).take 1 ↔ label h (z, i) = a := by
    rw [List.take_one_drop_eq_of_lt_length (show i.val < (C.get z).length by
      rw [(h _ (List.get_mem _ z)).1]; exact i.isLt)]
    simp [label, Fin.ext_iff, eq_comm]
  rcases x with ((⟨x, a⟩ | ⟨r, i, s | d⟩) | ⟨z, u⟩) <;>
    rcases y with ((⟨x', a'⟩ | ⟨y', i', s' | d'⟩) | ⟨z', u'⟩) <;>
    rw [hf _ _ _ rfl rfl] <;>
    simp only [rule, node, relates, join, links, copies, Fin.val_inj, drop]

/-! ## Polynomial-time tests on the actual encoding -/

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt

section Tests

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def Test (p : α → Prop) : Prop :=
  PolyRaw (fun x => @decide (p x) (Classical.propDecidable _))

private theorem Test.of_bool {p : α → Prop} {f : α → Bool} (h : PolyRaw f)
    (he : ∀ x, f x = true ↔ p x) : Test p := by
  classical
  exact h.congr fun x => Bool.eq_iff_iff.mpr (by rw [he, decide_eq_true_eq])

private theorem Test.const (p : Prop) : Test (fun _ : α => p) := PolyRaw.const _

private theorem Test.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun x => f x = g x := Test.of_bool ((hf.pair hg).comp PolyRaw.natEq) (by simp)

private theorem Test.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun x => f x < g x := Test.of_bool ((hf.pair hg).comp PolyRaw.natLt) (by simp)

private theorem Test.neg {p : α → Prop} (h : Test p) : Test fun x => ¬p x :=
  Test.of_bool (PolyRaw.boolOp (fun b _ => !b) h h) (by simp)

private theorem Test.and {p q : α → Prop} (hp : Test p) (hq : Test q) :
    Test fun x => p x ∧ q x := Test.of_bool (PolyRaw.boolOp Bool.and hp hq) (by simp)

private theorem Test.imp {p q : α → Prop} (hp : Test p) (hq : Test q) :
    Test fun x => p x → q x := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem Test.all {Z : Type} [Finite Z] {p : α → Z → Prop}
    (hp : ∀ z, Test fun x => p x z) : Test fun x => ∀ z, p x z := by
  classical
  let := Fintype.ofFinite Z
  suffices ∀ s : Finset Z, Test fun x => ∀ z ∈ s, p x z by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.const (α := α) True)
  | insert z s _ ih => simpa [Finset.forall_mem_insert] using (hp z).and ih

private theorem Test.branch {p : α → Prop} [DecidablePred p] {f g : α → β} (hp : Test p)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => if p x then f x else g x) := by
  simpa only [decide_eq_true_eq] using PolyRaw.ite hp hf hg

private theorem poly_filter {l : α → List β} {p : α → β → Prop}
    (hl : PolyRaw l) (hp : Test fun x : α × β => p x.1 x.2) :
    PolyRaw fun x => (l x).filter fun y => @decide (p x y) (Classical.propDecidable _) := by
  classical
  refine (PolyRaw.listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (hp.branch PolyRaw.snd.singleton PolyRaw.nil)).congr ?_
  intro x
  induction l x with
  | nil => rfl
  | cons y l ih => by_cases h : p x y <;> simp [h, ih]

private theorem Test.each {l : α → List β} {p : α → β → Prop}
    (hl : PolyRaw l) (hp : Test fun x : α × β => p x.1 x.2) :
    Test fun x => ∀ y ∈ l x, p x y := by
  have h := poly_filter (p := fun x y => ¬p x y) hl hp.neg
  apply Test.of_bool (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq)
  intro x
  simp [List.filter_eq_nil_iff]

private theorem Test.mem {l : α → List ℕ} {f : α → ℕ} (hf : PolyRaw f) (hl : PolyRaw l) :
    Test fun x => f x ∈ l x := by
  have h := Test.each (p := fun x y => ¬f x = y) hl
    (Test.eq (PolyRaw.fst.comp hf) PolyRaw.snd).neg
  simpa using h.neg

end Tests

private theorem poly_rule (p : A) (P : U → U → Prop) (z w : Tag A D U t) :
    Test (rule p P z w) := by
  have a : PolyRaw (fun x : Node × Node => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have b : PolyRaw (fun x : Node × Node => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have s : PolyRaw (fun x : Node × Node => x.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have r : PolyRaw (fun x : Node × Node => x.2.2.2) := PolyRaw.snd.comp PolyRaw.snd_snd
  rcases z with a' | (⟨i, d | d⟩ | u) <;> rcases w with b' | (⟨j, e | e⟩ | v) <;>
    first | exact Test.const False | exact Test.eq a b |
      exact (Test.eq a b).and (Test.const _) |
      exact (Test.const _).and
        (Test.mem a ((r.pair (PolyRaw.const j.val)).comp PolyRaw.dropTakeOne)) |
      exact (Test.const _).and
        (Test.mem b ((s.pair (PolyRaw.const i.val)).comp PolyRaw.dropTakeOne))

private theorem table [Fintype A] [Fintype D] [Fintype U] (p : A) (P : U → U → Prop) (t : ℕ) :
    ∃ F : Node × Node → Bool, PolyRaw F ∧ ∀ (z w : Tag A D U t) (x : Node × Node),
      x.1.2.1 = code z → x.2.2.1 = code w → (F x = true ↔ rule p P z w x) := by
  let T := Tag A D U t
  let r (x : Node × Node) (z w : T) :=
    x.1.2.1 = code z → x.2.2.1 = code w → rule p P z w x
  have hr : Test (fun x => ∀ z w, r x z w) := by
    apply Test.all
    intro z
    apply Test.all
    intro w
    exact (Test.eq (PolyRaw.fst.comp PolyRaw.snd_fst) (PolyRaw.const (code z))).imp
      ((Test.eq (PolyRaw.snd.comp PolyRaw.snd_fst) (PolyRaw.const (code w))).imp
        (poly_rule p P z w))
  refine ⟨_, hr, ?_⟩
  intro z w x hz hw
  simp [r, hz, hw, code_inj.eq_iff]

private theorem poly_emit {P : Node × Node → Bool} (h : PolyRaw P) :
    PolyRaw fun vs => emit vs P := by
  let E := Node × ℕ
  have prod : PolyRaw fun vs : List Node => vs.zipIdx.product vs.zipIdx := by
    refine (PolyRaw.listFlatMap (f := fun vs v => vs.zipIdx.map fun w => (v, w))
      PolyRaw.zipIdx (PolyRaw.listMap (PolyRaw.fst.comp PolyRaw.zipIdx)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))).congr ?_
    intro vs
    simp [List.product]
  let r (e : E × E) := decide (e.1.2 < e.2.2) && P (e.1.1, e.2.1)
  have ht : PolyRaw r := PolyRaw.boolOp Bool.and
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd_snd).comp PolyRaw.natLt)
    (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd_fst).comp h)
  have hf : PolyRaw fun vs : List Node => (vs.zipIdx.product vs.zipIdx).filter r := by
    refine (poly_filter (p := fun _ e => r e = true) prod
      (Test.of_bool (PolyRaw.snd.comp ht) (by intros; rfl))).congr ?_
    intro vs
    apply congrArg (fun g => (vs.zipIdx.product vs.zipIdx).filter g)
    funext e
    simp
  exact PolyRaw.length.pair (PolyRaw.listMap (f := fun _ e => (e.1.2, e.2.2)) hf
    ((PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)).pair (PolyRaw.snd.comp PolyRaw.snd_snd)))

private theorem poly_group {α : Type} [BitstringEncoding α] (keys : List ℕ)
    {i : α → ℕ} {r : α → List ℕ} (hi : PolyRaw i) (hr : PolyRaw r) :
    PolyRaw fun x => group keys (i x) (r x) :=
  PolyRaw.listMap (f := fun x k => (i x, k, r x)) (PolyRaw.const keys)
    ((PolyRaw.fst.comp hi).pair (PolyRaw.snd.pair (PolyRaw.fst.comp hr)))

private abbrev Input := List ℕ × Rows

private def num (t a d q r : ℕ) := r * t + q * (t * a / (a + d))

private theorem data_bound (z : Input) : z.1.length + z.2.length ≤ (bitEncode z).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  have := PolyRaw.length_le_encode_list z.1
  have := PolyRaw.length_le_encode_list z.2
  omega

private theorem poly_nodes (A D U : Type) [Fintype A] [Fintype D] [Fintype U] (t : ℕ) :
    PolyRaw fun z : Input => nodes A D U (t * z.1.length) t
      (num t (card A) (card D) z.1.length z.2.length) z.2 := by
  have a : PolyRaw (fun z : Input => z.1.length) := PolyRaw.fst.comp PolyRaw.length
  have b : PolyRaw (fun z : Input => z.2.length) := PolyRaw.snd.comp PolyRaw.length
  have hr := ((PolyRaw.const t).natMul a).range (Polynomial.C t * Polynomial.X)
    (fun z => by simpa using Nat.mul_le_mul_left t ((Nat.le_add_right _ _).trans (data_bound z)))
  let k := t * card A / (card A + card D)
  have hb := ((b.natMul (PolyRaw.const t)).natAdd (a.natMul (PolyRaw.const k))).range
    (Polynomial.X * Polynomial.C t + Polynomial.X * Polynomial.C k) (fun z => by
      have h := data_bound z
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))
  unfold nodes
  refine PolyRaw.append (PolyRaw.append ?_ ?_) ?_
  · exact PolyRaw.listFlatMap hr (poly_group _ PolyRaw.snd (PolyRaw.const []))
  · exact PolyRaw.listFlatMap (PolyRaw.snd.comp PolyRaw.zipIdx)
      (poly_group _ PolyRaw.snd_snd PolyRaw.snd_fst)
  · exact PolyRaw.listFlatMap hb (poly_group _ PolyRaw.snd (PolyRaw.const []))

private theorem poly_rows (c : ℕ) : PolyRaw fun z : Input => rows c z.1.length z.2 := by
  unfold rows
  refine PolyRaw.listFlatMap PolyRaw.snd ?_
  refine PolyRaw.listMap (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.rangeLength)) ?_
  unfold extend
  refine PolyRaw.append (PolyRaw.fst.comp PolyRaw.snd) ?_
  refine PolyRaw.listMap (PolyRaw.const (List.range c)) ?_
  have len : PolyRaw (fun x : ((Input × List ℕ) × ℕ) × ℕ => x.1.1.1.1.length) :=
    ((PolyRaw.fst.comp PolyRaw.fst).comp (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.length
  exact (((PolyRaw.const 3).natMul len).natAdd ((PolyRaw.fst.comp PolyRaw.snd).natMul
    (PolyRaw.const c))).natAdd PolyRaw.snd

private abbrev Inst := ExactCoverBy3SetsInstance

private theorem poly_good : Test (fun x : Inst => Good (3 * x.1) 3 x.2) := by
  have hn : Test (fun l : List ℕ => l.Nodup) := by
    have henc : PolyRaw fun l : List ℕ => bitEncode l :=
      ⟨bitEncode, Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
    apply Test.of_bool (henc.comp (PolyRaw.of_bits (BanksWinner.polyNodupRaw true polyId)))
    intro l
    rw [BanksWinner.nodupRaw_nat (bitDecode_bitEncode l), decide_eq_true_eq]
  refine Test.each (p := fun (x : Inst) (r : List ℕ) =>
    r.length = 3 ∧ r.Nodup ∧ ∀ i ∈ r, i < 3 * x.1)
    PolyRaw.snd ((Test.eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)).and ?_)
  have ht : Test fun x : Inst × List ℕ => x.2.Nodup := PolyRaw.snd.comp hn
  refine ht.and (Test.each (p := fun (x : Inst × List ℕ) i => i < 3 * x.1.1) PolyRaw.snd ?_)
  exact Test.lt PolyRaw.snd ((PolyRaw.const 3).natMul
    (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))

-- The binary count can exceed any polynomial in the input length. In that case
-- a cover is impossible, and the emitter need not enumerate any elements.
private def bounded (x : Inst) := if x.2.length < x.1 then 0 else x.1

private theorem poly_input : PolyRaw fun x : Inst => (List.range (bounded x), x.2) := by
  have ha : PolyRaw (fun x : Inst => x.1) := PolyRaw.fst
  have hb : PolyRaw (fun x : Inst => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  have h : PolyRaw bounded := (Test.lt hb ha).branch (PolyRaw.const 0) ha
  refine (h.range Polynomial.X ?_).pair PolyRaw.snd
  intro x
  rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append]
  have := PolyRaw.length_le_encode_list x.2
  unfold bounded
  split <;> omega

private def graph (A D U : Type) [Fintype A] [Fintype D] [Fintype U]
    (c : ℕ) (P : Node × Node → Bool) (q : ℕ) (C : Rows) :=
  let B := rows c q C
  emit (nodes A D U ((3 + c) * q) (3 + c) (num (3 + c) (card A) (card D) q B.length) B) P

open Classical in
private def reduce (A D U : Type) [Fintype A] [Fintype D] [Fintype U]
    (c : ℕ) (P : Node × Node → Bool) (m : ℕ) (hs : Edges) (x : Inst) : PerfectHPackingInstance :=
  if Good (3 * x.1) 3 x.2 then
    if x.1 = 0 then (m, hs)
    else if x.2.length < x.1 then (0, [])
    else graph A D U c P (bounded x) x.2
  else (0, [])

private theorem poly_reduce (A D U : Type) [Fintype A] [Fintype D] [Fintype U]
    (c : ℕ) {P : Node × Node → Bool} (h : PolyRaw P) (m : ℕ) (hs : Edges) :
    PolyRaw (reduce A D U c P m hs) := by
  classical
  have hp := (poly_input.comp ((PolyRaw.fst.pair (poly_rows c)).comp
    (poly_nodes A D U (3 + c)))).comp (poly_emit h)
  have hg : PolyRaw fun x : Inst => graph A D U c P (bounded x) x.2 := by
    refine hp.congr ?_
    intro x
    simp [graph]
  unfold reduce
  have ha : PolyRaw (fun x : Inst => x.1) := PolyRaw.fst
  have hb : PolyRaw (fun x : Inst => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  exact poly_good.branch ((Test.eq ha (PolyRaw.const 0)).branch (PolyRaw.const (m, hs))
    ((Test.lt hb ha).branch (PolyRaw.const (0, [])) hg)) (PolyRaw.const (0, []))

/-! ## Assembly -/

variable {V : Type} {m c : ℕ} {hs : Edges} {G : SimpleGraph V} {p : A}
  {j : V ≃ A ⊕ D} {P : U → U → Prop} {F : Node × Node → Bool}

section
variable [Fintype A] [Fintype D] [Fintype V] [Fintype U]

private theorem graph_correct (hv : ValidPattern m hs) (e : V ⊕ U ≃ Fin m)
    (he : ∀ x y, (edgeGraph m hs).Adj (e x) (e y) ↔ join G.Adj P x y)
    (h : Split G p j) (ht : ∀ k, card A + card D ∣ k * card A ↔ 3 + c ∣ k)
    (hf : ∀ (z w : Tag A D U (3 + c)) (x : Node × Node), x.1.2.1 = code z →
      x.2.2.1 = code w → (F x = true ↔ rule p P z w x))
    (hq : 0 < q) (hw : Good (3 * q) 3 C) :
    perfectHPackingDec m hs (bitEncode (graph A D U c F q C)) = true ↔ Exact (3 * q) C := by
  let B := rows c q C
  let t := 3 + c
  let n := t * q
  let b := num t (card A) (card D) q B.length
  let W := Host (Fin n) (Fin B.length) (Fin t) A D
  have hg : Good n t B := good_rows c hw
  have hcard : card V = card A + card D := by simpa using card_congr j
  have hcard' : card V + card U = m := by simpa using card_congr e
  have ha : 0 < card A := card_pos_iff.mpr ⟨p⟩
  have hm : 0 < m := by omega
  have hdiv : card A + card D ∣ t * card A := (ht t).mpr (dvd_refl t)
  have heq : b * card V = card W := by
    simp only [W, Host, card_sum, card_prod, card_fin, b, num, n, hcard, add_mul,
      mul_assoc, Nat.div_mul_cancel hdiv]
    ring
  have hb : 0 < b := by
    have hpos : 0 < card W := by
      simp only [W, Host, card_sum, card_prod, card_fin]
      exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by unfold t; omega) hq) ha) _
    rw [← heq] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hsize : card (World A D U n t b B) = b * m := by
    change card (W ⊕ Fin b × U) = _
    rw [card_sum, card_prod, card_fin, ← heq, ← mul_add, hcard']
  have hsP (u v) (h : P u v) : P v u := (he (.inr v) (.inr u)).mp
    ((he (.inr u) (.inr v)).mpr h).symm
  have hd := emit_spec (R := relates (b := b) p P hg) hv hm hb hsize (nodes A D U n t b B) F
    node node_inj node_mem node_length (rule_spec p P F hf hg) (relates_symm p P hsP hg)
  have ht' (k) : card A + card D ∣ k * card A ↔ card (Fin t) ∣ k := by
    rw [card_fin]; exact ht k
  refine hd.trans ((pad e he).trans ?_)
  rw [exact_rows c hw, pick_iff]
  have hcover : Cover (label hg) ↔ ∃ s, Pick n B s := exists_congr fun s => (pick_label hg s).symm
  exact (Iff.intro (cover_of_factor h ht')
    (factor_of_cover h ht' (by rw [card_fin]; exact heq))).trans hcover

end

private theorem reject (hm : 0 < m) (hs : Edges) :
    perfectHPackingDec m hs (bitEncode ((0, []) : PerfectHPackingInstance)) = false := by
  have hn : ¬ WellFormed (withPattern m hs (0, [])) := by
    rintro ⟨_, _, q, hq, he⟩
    exact (Nat.mul_pos hq hm).ne' he.symm
  simp [perfectHPackingDec, bitDecode_bitEncode, hn]

private theorem accept (hv : ValidPattern m hs) (hm : 0 < m) :
    perfectHPackingDec m hs (bitEncode (m, hs)) = true := by
  apply (factor_dec (q := 1) (R := (edgeGraph m hs).Adj) hv hv.1 one_pos (one_mul m).symm
    hm (Equiv.refl _) (fun _ _ _ => Iff.rfl)).mpr
  exact ⟨Equiv.uniqueProd _ _, fun _ _ _ h => h⟩

open FrameLoop

private theorem reduction [Fintype A] [Fintype D] [Fintype V] [Finite U]
    (hv : ValidPattern m hs) (e : V ⊕ U ≃ Fin m)
    (he : ∀ x y, (edgeGraph m hs).Adj (e x) (e y) ↔ join G.Adj P x y)
    (h : Split G p j) (ht : ∀ k, card A + card D ∣ k * card A ↔ 3 + c ∣ k) :
    Cslib.Complexity.PolyManyOneRed ExactCoverBy3Sets.exactCoverBy3SetsDec
      (perfectHPackingDec m hs) := by
  classical
  let := Fintype.ofFinite U
  obtain ⟨F, hF, hf⟩ := table (D := D) p P (3 + c)
  let f := reduce A D U c F m hs
  let bad : PerfectHPackingInstance := (0, [])
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hp := ComplexityTheory.IsPolyTime.comp
    (PolyRaw.decodeElim hc hd (poly_reduce A D U c hF m hs) bad)
    Complexity.KeyTheorems.PHCollapse.polyEncode
  have hm : 0 < m := by
    obtain ⟨v⟩ := h.conn.nonempty
    exact Nat.zero_lt_of_lt (e (.inl v)).isLt
  refine ⟨fun x => bitEncode ((bitDecode (α := Inst) x).elim bad f), hp, fun x => ?_⟩
  dsimp only
  unfold ExactCoverBy3Sets.exactCoverBy3SetsDec
  cases hx : bitDecode (α := Inst) x with
  | none => exact (reject hm hs).symm
  | some i =>
    obtain ⟨q, C⟩ := i
    rw [Bool.eq_iff_iff]
    change decide (ExactCoverBy3Sets.WellFormed (q, C) ∧ ExactCoverBy3SetsFeasible (q, C)) = true ↔
      perfectHPackingDec m hs (bitEncode (reduce A D U c F m hs (q, C))) = true
    rw [decide_eq_true_eq]
    change Good (3 * q) 3 C ∧ Exact (3 * q) C ↔ _
    by_cases hw : Good (3 * q) 3 C
    · by_cases hq : q = 0
      · subst q
        have he' : Exact (3 * 0) C := ⟨[], List.nil_sublist _, by simp⟩
        simp only [reduce, hw, he', ite_true, accept hv hm, true_and]
      by_cases hs' : C.length < q
      · have hn : ¬Exact (3 * q) C := fun h => hs'.not_ge (small_input hw h)
        simp [reduce, hw, hq, hs', hn, reject hm hs]
      simp only [reduce, hw, hq, hs', bounded, ite_true, ite_false, true_and]
      exact (graph_correct hv e he h ht hf (Nat.pos_of_ne_zero hq) hw).symm
    · simp [reduce, hw, reject hm hs]

end

/-- **SAT reduces to PERFECT H-PACKING for every fixed `H` with a connected component of at least
3 vertices.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kirkpatrick and Hell (1978); Garey and Johnson (1979),
comment to [GT12]. -/
public theorem satDec_polyManyOneRed_perfectHPacking (m : ℕ) (hs : List (ℕ × ℕ))
    (hH : ValidPattern m hs) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (perfectHPackingDec m hs) := by
  classical
  apply ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
  obtain ⟨K, hK⟩ := hH.2
  let H := edgeGraph m hs
  let U := {v : Fin m // v ∉ K.supp}
  let P (u v : U) := H.Adj u.val v.val
  let e : K ⊕ U ≃ Fin m := Equiv.sumCompl (· ∈ K.supp)
  have he (x y) : H.Adj (e x) (e y) ↔ join K.toSimpleGraph.Adj P x y := by
    have hn (u : K) (v : U) (h : H.Adj u.val v.val) : False := by
      apply v.property
      rw [K.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr h.symm.reachable).trans
        ((K.mem_supp_iff _).mp u.property)
    rcases x with u | u <;> rcases y with v | v
    · rfl
    · exact iff_false_intro (hn u v)
    · exact iff_false_intro (fun h => hn v u h.symm)
    · rfl
  rw [K.ncard_supp, Nat.card_eq_fintype_card] at hK
  obtain ⟨A, D, _, _, p, j, h⟩ := split_exists _ K.connected_toSimpleGraph hK
  obtain ⟨t, ht, hd⟩ := period (card_pos_iff.mpr ⟨p⟩) h.pos h.unequal
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact reduction hH e he h hd

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
