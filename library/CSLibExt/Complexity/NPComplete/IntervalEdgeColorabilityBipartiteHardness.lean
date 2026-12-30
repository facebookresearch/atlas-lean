/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to interval edge-colorability of bipartite graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness (target)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Label := Bool × ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private def step (n : ℕ) := 6 * n
private def period (n : ℕ) := step n * (n + 1)
private def width (n : ℕ) := period n + 2 * n

private def pin (n j u i : ℕ) : Label := (false, u, i, if u = n then j else 0)
private def hub (n : ℕ) (e : ℕ × ℕ) (j u : ℕ) : Label :=
  (true, j, if u = e.1 ∨ u = e.2 then n else u, 0)

private def number (x : Label) : ℕ := TM2Recursive.bitsVal (bitEncode x ++ [true])
private def bound (n : ℕ) := 2 ^ (10 * (width n + n + 1))

private def output (n b : ℕ) (es : Edges) : Edges :=
  ((n, n) :: es).zipIdx.flatMap fun ej =>
    (List.range (n + 1)).flatMap fun u =>
      (List.range b).map fun i =>
        (number (pin n ej.2 u i), number (hub n ej.1 ej.2 u))

private def instanceOf (n : ℕ) (es : Edges) : IntervalEdgeColorabilityBipartiteInstance :=
  (bound n, output n (width n) es)

private abbrev Col (es : Edges) := Fin (es.length + 1)
private abbrev Cell (n : ℕ) (es : Edges) := Col es × Fin (n + 1) × Fin (width n)
private def entry (n : ℕ) (es : Edges) (j : Col es) :=
  ((n, n) :: es)[j.val]'(by simpa using j.isLt)
private def left (n : ℕ) (es : Edges) (a : Cell n es) := pin n a.1 a.2.1 a.2.2
private def right (n : ℕ) (es : Edges) (a : Cell n es) :=
  hub n (entry n es a.1) a.1 a.2.1

private structure Valid (n : ℕ) (es : Edges) : Prop where
  size : es.length < n
  ends : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private def Bands {α : Type} (p : α → Label) (c : α → ℕ) : Prop :=
  ∀ a b, p a = p b → (c a = c b → a = b) ∧
    ∀ k, c a ≤ k → k ≤ c b → ∃ d, p d = p a ∧ c d = k

private def Scheduled (n : ℕ) (es : Edges) : Prop :=
  ∃ c : Cell n es → ℕ, Bands (left n es) c ∧ Bands (right n es) c

private def Gap (n a b : ℕ) : Prop :=
  a + period n ≤ b ∧ b ≤ a + 2 * period n + step n

private def Separated (n : ℕ) (es : Edges) : Prop :=
  ∃ s : ℕ → ℕ, ∀ e ∈ es, Gap n (s e.1) (s e.2) ∨ Gap n (s e.2) (s e.1)

private def Proper (es : Edges) : Prop := ∃ f : ℕ → Fin 3, ∀ e ∈ es, f e.1 ≠ f e.2

variable {n : ℕ} {es : Edges}

private theorem number_encode (x : Label) : bitEncode (number x) = bitEncode x ++ [true] :=
  EmitSS.encodeNat_bitsVal _ (by simp)

private theorem number_inj : Function.Injective number := by
  intro x y he
  have eq := congrArg bitEncode he
  rw [number_encode, number_encode, List.append_cancel_right_eq] at eq
  simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := Label)) eq

private theorem number_lt (tag : Bool) {a b d : ℕ} (ha : a ≤ width n + n)
    (hb : b ≤ width n + n) (hd : d ≤ width n + n) :
    number (tag, a, b, d) < bound n := by
  have size (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [bound, ← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, number_encode]
  simp only [PolyRaw.encode_pair, PolyRaw.encode_bool, List.length_append, length_delimit,
    List.length_cons, List.length_nil, BinaryNatEncoding.length_bitEncode]
  have := size a
  have := size b
  have := size d
  omega

private def arc (n : ℕ) (es : Edges) (a : Cell n es) :=
  (number (left n es a), number (right n es a))

private theorem arc_inj (n : ℕ) (es : Edges) : Function.Injective (arc n es) := by
  rintro ⟨j, u, i⟩ ⟨k, v, l⟩ eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  have hl := number_inj h₁
  have hr := number_inj h₂
  simp only [left, pin, right, hub, Prod.mk.injEq] at hl hr
  rw [Fin.ext hr.2.1, Fin.ext hl.2.1, Fin.ext hl.2.2.1]

private def cells (n : ℕ) (es : Edges) : List (Cell n es) :=
  List.finRange (es.length + 1) ×ˢ (List.finRange (n + 1) ×ˢ List.finRange (width n))

private theorem output_eq (n : ℕ) (es : Edges) :
    output n (width n) es = (cells n es).map (arc n es) := by
  have range (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
    apply List.ext_getElem <;> simp
  have cols : ((n, n) :: es).zipIdx = (List.finRange (es.length + 1)).map
      (fun j => (entry n es j, j.val)) := by
    apply List.ext_getElem
    · simp only [List.length_zipIdx, List.length_cons, List.length_map, List.length_finRange]
    intro i hi hi'
    rw [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Nat.zero_add]
    rfl
  simp only [output, cols, range, cells, SProd.sprod, List.product, List.flatMap_map,
    List.map_map, List.map_flatMap, Function.comp_def]
  rfl

private theorem arc_mem (n : ℕ) (es : Edges) (e : ℕ × ℕ) :
    e ∈ (instanceOf n es).2 ↔ ∃ a, arc n es a = e := by
  simp [instanceOf, output_eq, cells, List.mem_product]

private theorem color_iff {α V : Type} [Finite α] [Nonempty α] {G : SimpleGraph V}
    (E : α ≃ G.edgeSet) (l r : α → Label) (idV : V → ℕ)
    (dis : ∀ a b, l a ≠ r b)
    (mem : ∀ v a, v ∈ (E a).val ↔ idV v = number (l a) ∨ idV v = number (r a))
    (existsL : ∀ a, ∃ v, idV v = number (l a)) (existsR : ∀ a, ∃ v, idV v = number (r a)) :
    (∃ t : ℕ, 0 < t ∧ ∃ c : G.lineGraph.Coloring (Fin t), IsIntervalColoring G c) ↔
      ∃ c : α → ℕ, Bands l c ∧ Bands r c := by
  classical
  constructor
  · rintro ⟨t, -, c, -, ho⟩
    let f (a : α) := (c (E a)).val
    have side (p : α → Label) (hp : ∀ a, ∃ v, ∀ b, v ∈ (E b).val ↔ p b = p a) :
        Bands p f := by
      intro a b h
      obtain ⟨v, hv⟩ := hp a
      have ha := (hv a).mpr rfl
      have hb := (hv b).mpr h.symm
      constructor
      · intro eq
        by_contra ne
        exact c.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨E.injective.ne ne, v, ha, hb⟩) (Fin.ext eq)
      · intro k lo hi
        let k' : Fin t := ⟨k, hi.trans_lt (c (E b)).isLt⟩
        obtain ⟨d, hd, hd'⟩ := (ho v).out (x := c (E a)) ⟨E a, ha, rfl⟩
          (y := c (E b)) ⟨E b, hb, rfl⟩ (show k' ∈ Set.Icc _ _ from ⟨lo, hi⟩)
        obtain ⟨z, rfl⟩ := E.surjective d
        exact ⟨z, (hv z).mp hd, congrArg Fin.val hd'⟩
    refine ⟨f, side l ?_, side r ?_⟩
    · intro a
      obtain ⟨v, hv⟩ := existsL a
      exact ⟨v, fun b => by rw [mem, hv]; simp [number_inj.eq_iff, dis a b, eq_comm]⟩
    · intro a
      obtain ⟨v, hv⟩ := existsR a
      exact ⟨v, fun b => by rw [mem, hv]; simp [number_inj.eq_iff, (dis b a).symm, eq_comm]⟩
  · rintro ⟨c, hl, hr⟩
    have both (v : V) (a b : α) (ha : v ∈ (E a).val) (hb : v ∈ (E b).val) :
        (c a = c b → a = b) ∧ ∀ k, c a ≤ k → k ≤ c b → ∃ d, v ∈ (E d).val ∧ c d = k := by
      have use (p : α → Label) (hp : Bands p c) (h : p a = p b)
          (hd : ∀ d, p d = p a → v ∈ (E d).val) :
          (c a = c b → a = b) ∧ ∀ k, c a ≤ k → k ≤ c b → ∃ d, v ∈ (E d).val ∧ c d = k := by
        refine ⟨(hp a b h).1, fun k lo hi => ?_⟩
        obtain ⟨d, he, eq⟩ := (hp a b h).2 k lo hi
        exact ⟨d, hd d he, eq⟩
      rcases (mem v a).mp ha with h | h <;> rcases (mem v b).mp hb with h' | h'
      · exact use l hl (number_inj (h.symm.trans h')) fun d he =>
          (mem v d).mpr (Or.inl (he.symm ▸ h))
      · exact (dis a b (number_inj (h.symm.trans h'))).elim
      · exact (dis b a (number_inj (h'.symm.trans h))).elim
      · exact use r hr (number_inj (h.symm.trans h')) fun d he =>
          (mem v d).mpr (Or.inr (he.symm ▸ h))
    let _ := Fintype.ofFinite α
    let s := Finset.univ.image c
    let iso := s.orderIsoOfFin rfl
    let val (a : α) : s := ⟨c a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    let paint (e : G.edgeSet) := iso.symm (val (E.symm e))
    have onE (a : α) : paint (E a) = iso.symm (val a) := by simp [paint]
    have proper : ∀ {a b}, G.lineGraph.Adj a b → paint a ≠ paint b := by
      intro a b he
      obtain ⟨x, rfl⟩ := E.surjective a
      obtain ⟨y, rfl⟩ := E.surjective b
      obtain ⟨hne, v, hx, hy⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp he
      rw [onE, onE]
      exact fun eq => hne (congrArg E ((both v x y hx hy).1
        (congrArg Subtype.val (iso.symm.injective eq))))
    refine ⟨s.card, Finset.card_pos.mpr (Finset.univ_nonempty.image _),
      SimpleGraph.Coloring.mk paint proper, ?_, ?_⟩
    · intro k
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (iso k).property
      exact ⟨E a, (onE a).trans (iso.symm_apply_eq.mpr (Subtype.ext ha))⟩
    · intro v
      constructor
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k ⟨lo, hi⟩
      obtain ⟨x, rfl⟩ := E.surjective a
      obtain ⟨y, rfl⟩ := E.surjective b
      change paint (E x) ≤ k at lo
      change k ≤ paint (E y) at hi
      rw [onE, iso.symm_apply_le] at lo
      rw [onE, iso.le_symm_apply] at hi
      obtain ⟨d, hd, eq⟩ := (both v x y ha hb).2 (iso k).val lo hi
      exact ⟨E d, hd, (onE d).trans (iso.symm_apply_eq.mpr (Subtype.ext eq))⟩

private theorem graph_spec (h : Valid n es) :
    WellFormed (instanceOf n es) ∧
      (IntervalEdgeColorabilityBipartiteFeasible (instanceOf n es) ↔ Scheduled n es) := by
  classical
  have hn := h.size
  have hw : 0 < width n := by unfold width; omega
  let _ : NeZero (width n) := ⟨hw.ne'⟩
  let V := Fin (instanceOf n es).1
  let G := Graph (instanceOf n es)
  have bounds (a : Cell n es) :
      number (left n es a) < bound n ∧ number (right n es a) < bound n := by
    obtain ⟨j, u, i⟩ := a
    have hj : j.val < n := j.isLt.trans_le hn
    simp only [left, right, pin, hub]
    constructor <;> apply number_lt <;> first | omega | (split <;> omega)
  let L (a : Cell n es) : V := ⟨_, (bounds a).1⟩
  let R (a : Cell n es) : V := ⟨_, (bounds a).2⟩
  have dis (a b : Cell n es) : left n es a ≠ right n es b := by
    simp [left, right, pin, hub]
  have lr (a b : Cell n es) : L a ≠ R b := fun he =>
    dis a b (number_inj (congrArg Fin.val he))
  have adj (u v : V) : G.Adj u v ↔
      (∃ a, L a = u ∧ R a = v) ∨ (∃ a, L a = v ∧ R a = u) := by
    change u ≠ v ∧ ((u.val, v.val) ∈ (instanceOf n es).2 ∨
      (v.val, u.val) ∈ (instanceOf n es).2) ↔ _
    rw [arc_mem, arc_mem]
    constructor
    · rintro ⟨-, ⟨a, he⟩ | ⟨a, he⟩⟩
      · exact Or.inl ⟨a, Fin.ext (Prod.mk.inj he).1, Fin.ext (Prod.mk.inj he).2⟩
      · exact Or.inr ⟨a, Fin.ext (Prod.mk.inj he).1, Fin.ext (Prod.mk.inj he).2⟩
    · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
      · exact ⟨lr a a, Or.inl ⟨a, rfl⟩⟩
      · exact ⟨(lr a a).symm, Or.inr ⟨a, rfl⟩⟩
  constructor
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (output n (width n) es).Nodup
      rw [output_eq]
      exact ((List.nodup_finRange _).product ((List.nodup_finRange _).product
        (List.nodup_finRange _))).map (arc_inj n es)
    · intro e he
      obtain ⟨a, rfl⟩ := (arc_mem n es e).mp he
      refine ⟨(bounds a).1, (bounds a).2, fun eq => lr a a (Fin.ext eq), ?_⟩
      intro rev
      obtain ⟨b, hb⟩ := (arc_mem n es _).mp rev
      exact lr b a (Fin.ext (Prod.mk.inj hb).1)
    · let side (v : V) : Fin 2 := if ∃ a, L a = v then 0 else 1
      have side_ne (a : Cell n es) : side (L a) ≠ side (R a) := by
        have hL : ∃ b, L b = L a := ⟨a, rfl⟩
        have hR : ¬∃ b, L b = R a := fun ⟨b, hb⟩ => lr b a hb
        unfold side
        rw [ite_eq_left hL, ite_eq_right hR]
        decide
      refine ⟨SimpleGraph.Coloring.mk side ?_⟩
      intro x y he
      rcases (adj x y).mp he with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · exact side_ne a
      · exact (side_ne a).symm
  · let E (a : Cell n es) : G.edgeSet :=
      ⟨s(L a, R a), G.mem_edgeSet.mpr ((adj _ _).mpr (Or.inl ⟨a, rfl, rfl⟩))⟩
    have bi : Function.Bijective E := by
      constructor
      · intro a b he
        rcases Sym2.eq_iff.mp (show s(L a, R a) = s(L b, R b) from congrArg Subtype.val he) with
          ⟨hl, hr⟩ | ⟨hl, -⟩
        · exact arc_inj n es (Prod.ext (congrArg Fin.val hl) (congrArg Fin.val hr))
        · exact (lr a b hl).elim
      · rintro ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ x y =>
          rcases (adj x y).mp (G.mem_edgeSet.mp he) with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
          · exact ⟨a, rfl⟩
          · exact ⟨a, Subtype.ext Sym2.eq_swap⟩
    apply color_iff (Equiv.ofBijective E bi) (left n es) (right n es) Fin.val dis _
      (fun a => ⟨L a, rfl⟩) (fun a => ⟨R a, rfl⟩)
    intro v a
    change v ∈ s(L a, R a) ↔ v.val = (L a).val ∨ v.val = (R a).val
    simp only [Sym2.mem_iff, Fin.val_inj]

private def tone (n : ℕ) (f : ℕ → Fin 3) (e : ℕ × ℕ) (u : ℕ) : Fin 3 :=
  if u = n then -(f e.1 + f e.2) else f u

private theorem palette (h : Valid n es) (f : ℕ → Fin 3) (hf : ∀ e ∈ es, f e.1 ≠ f e.2)
    (j : Col es) (u v : Fin (n + 1)) (hne : u ≠ v)
    (hh : hub n (entry n es j) j u = hub n (entry n es j) j v) :
    tone n f (entry n es j) u ≠ tone n f (entry n es j) v ∧
    ∀ d : Fin 3, ∃ w : Fin (n + 1), hub n (entry n es j) j w = hub n (entry n es j) j u ∧
      tone n f (entry n es j) w = d := by
  have ee : entry n es j ∈ ((n, n) :: es) := List.getElem_mem _
  rcases List.mem_cons.mp ee with e | e
  · rw [e] at hh
    simp only [hub, Prod.mk.injEq, or_self] at hh
    exact (hne (Fin.ext (by split_ifs at hh <;> omega))).elim
  generalize entry n es j = z at e hh ⊢
  obtain ⟨x, y⟩ := z
  obtain ⟨hx, hy, hd⟩ := h.ends (x, y) e
  have hf' := hf (x, y) e
  simp only at hx hy hd hf'
  have triple : ∀ a b : Fin 3, a ≠ b →
      a ≠ -(a + b) ∧ b ≠ -(a + b) ∧ ∀ d : Fin 3, a = d ∨ b = d ∨ -(a + b) = d := by decide
  obtain ⟨ha, hb, hall⟩ := triple _ _ hf'
  simp only [hub, Prod.mk.injEq] at hh
  have neq : u.val ≠ v.val := fun he => hne (Fin.ext he)
  have hu : u.val = x ∨ u.val = y ∨ u.val = n := by split_ifs at hh <;> grind
  have hv : v.val = x ∨ v.val = y ∨ v.val = n := by split_ifs at hh <;> grind
  constructor
  · simp only [tone]
    grind
  · intro d
    have center : hub n (x, y) j u = (true, j.val, n, 0) := by
      rcases hu with hu | hu | hu <;> simp [hub, hu]
    rw [center]
    rcases hall d with h₁ | h₂ | h₃
    · exact ⟨⟨x, by omega⟩, by simp [hub, tone, hx.ne, h₁]⟩
    · exact ⟨⟨y, by omega⟩, by simp [hub, tone, hy.ne, h₂]⟩
    · exact ⟨Fin.last n, by simp [hub, tone, h₃]⟩

private theorem schedule (h : Valid n es) (hc : Proper es) : Scheduled n es := by
  obtain ⟨f, hf⟩ := hc
  have hw : 0 < width n := by have := h.size; unfold width; omega
  let t (j : Col es) (u : Fin (n + 1)) := tone n f (entry n es j) u
  let c (a : Cell n es) := a.1.val + (a.2.2.val + width n * (t a.1 a.2.1).val)
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨j, u, i⟩ ⟨k, v, l⟩ he
    simp only [left, pin, Prod.mk.injEq] at he
    obtain rfl : u = v := Fin.ext he.2.1
    obtain rfl : i = l := Fin.ext he.2.2.1
    by_cases hu : u.val = n
    · have hj : j = k := Fin.ext (by simpa [hu] using he.2.2.2)
      subst k
      exact ⟨fun _ => rfl, fun r lo hi => ⟨_, rfl, le_antisymm lo hi⟩⟩
    let b := i.val + width n * (f u).val
    have ec (z : Col es) : c (z, u, i) = z.val + b := by simp [c, t, b, tone, hu]
    rw [ec, ec]
    refine ⟨fun eq => by rw [Fin.ext (Nat.add_right_cancel eq)], ?_⟩
    intro r lo hi
    let z : Col es := ⟨r - b, by have := k.isLt; omega⟩
    exact ⟨(z, u, i), by simp [left, pin, hu], by rw [ec]; dsimp [z]; omega⟩
  · rintro ⟨j, u, i⟩ ⟨k, v, l⟩ he
    have hj : j = k := Fin.ext (congrArg (fun x : Label => x.2.1) he)
    subst k
    change hub n (entry n es j) j u = hub n (entry n es j) j v at he
    by_cases huv : u = v
    · subst v
      simp only [c]
      refine ⟨fun eq => by rw [Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel eq))], ?_⟩
      intro r lo hi
      let a : Fin (width n) := ⟨r - j.val - width n * (t j u).val, by omega⟩
      exact ⟨(j, u, a), rfl, by dsimp [a]; omega⟩
    obtain ⟨hne, hall⟩ := palette h f hf j u v huv he
    simp only [c]
    constructor
    · intro eq
      have hd := congrArg (fun a => a / width n) (Nat.add_left_cancel eq)
      simp only [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt i.isLt,
        Nat.div_eq_of_lt l.isLt, zero_add] at hd
      exact (hne (Fin.ext hd)).elim
    · intro r lo hi
      have upper : r - j.val < 3 * width n := by
        have ht := Nat.mul_le_mul_left (width n) (show (t j v).val ≤ 2 by omega)
        rw [Nat.mul_two] at ht
        omega
      let d : Fin 3 := ⟨(r - j.val) / width n, (Nat.div_lt_iff_lt_mul hw).mpr upper⟩
      let a : Fin (width n) := ⟨(r - j.val) % width n, Nat.mod_lt _ hw⟩
      obtain ⟨w, hew, htw⟩ := hall d
      change t j w = d at htw
      refine ⟨(j, w, a), hew, ?_⟩
      dsimp only
      rw [htw]
      dsimp only [a, d]
      rw [Nat.mod_add_div]
      omega

private theorem span {α β : Type} [Fintype β] {p : α → Label} {c : α → ℕ}
    (h : Bands p c) (a b : α) (he : p a = p b) (g : β → α)
    (hg : ∀ d, p d = p a → ∃ i, g i = d) : c b < c a + Fintype.card β := by
  have sub : Finset.Icc (c a) (c b) ⊆ Finset.univ.image (c ∘ g) := by
    intro k hk
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
    obtain ⟨d, hd, hd'⟩ := (h a b he).2 k hl hr
    obtain ⟨i, rfl⟩ := hg d hd
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hd'⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_univ] at this
  omega

private theorem pack {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    {l r : ℕ} (hr : l ≤ r) (h : ∀ i, l ≤ f i ∧ f i < r) : l + Fintype.card α ≤ r := by
  have sub : Finset.univ.image f ⊆ Finset.Ico l r := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr (h i)
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Nat.card_Ico] at this
  omega

private theorem forced_gap {a b : ℕ} (hab : a ≤ b)
    (f g : Fin (width n) → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ i j, f i ≠ g j)
    (h₁ : ∀ i, a ≤ f i + n ∧ f i < a + width n + n)
    (h₂ : ∀ i, b ≤ g i + n ∧ g i < b + width n + n)
    (ht : ∃ i, f i ≤ a + n) (hs : ∀ i j, g j < f i + 3 * width n) : Gap n a b := by
  have hfg : Function.Injective (Sum.elim f g) := by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (hf he)
    · exact (hd i j he).elim
    · exact (hd j i he.symm).elim
    · exact congrArg Sum.inr (hg he)
  have hlow := pack (Sum.elim f g) hfg (l := a - n) (r := b + width n + n) (by omega) (by
    rintro (i | i)
    · change a - n ≤ f i ∧ f i < _
      have := h₁ i
      omega
    · change a - n ≤ g i ∧ g i < _
      have := h₂ i
      omega)
  obtain ⟨i, hi⟩ := ht
  have hhigh := pack g hg (l := b - n) (r := a + n + 3 * width n) (by
    have := h₂ i
    have := hs i i
    omega) (by
      intro j
      have := h₂ j
      have := hs i j
      omega)
  rw [Fintype.card_sum, Fintype.card_fin] at hlow
  rw [Fintype.card_fin] at hhigh
  unfold Gap
  unfold width at hlow hhigh
  change a + period n ≤ b ∧ b ≤ a + 2 * period n + 6 * n
  omega

private theorem separation (h : Valid n es) (hc : Scheduled n es) : Separated n es := by
  obtain ⟨c, hl, hr⟩ := hc
  have hn := h.size
  have hw : 0 < width n := by unfold width; omega
  let _ : NeZero (width n) := ⟨hw.ne'⟩
  have move (u : Fin (n + 1)) (hu : u.val < n) (i : Fin (width n)) (j k : Col es) :
      c (j, u, i) < c (k, u, i) + n := by
    have a := span hl (k, u, i) (j, u, i) (by simp [left, pin, hu.ne])
      (fun l : Col es => (l, u, i)) (by
        rintro ⟨l, v, t⟩ he
        simp only [left, pin, Prod.mk.injEq] at he
        exact ⟨l, by rw [Fin.ext he.2.1, Fin.ext he.2.2.1]⟩)
    simp only [Col, Fintype.card_fin] at a
    omega
  have mins (u : Fin (n + 1)) : ∃ i : Fin (width n), ∀ k, c (0, u, i) ≤ c (0, u, k) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (width n) => c (0, u, i)) Finset.univ_nonempty
    exact ⟨i, fun k => hi k (Finset.mem_univ _)⟩
  choose idx hidx using mins
  let start (u : Fin (n + 1)) := c (0, u, idx u)
  have base (u : Fin (n + 1)) (i : Fin (width n)) : c (0, u, i) < start u + width n := by
    have a := span hr (0, u, idx u) (0, u, i) rfl (fun t : Fin (width n) => (0, u, t)) (by
      rintro ⟨j, v, t⟩ he
      have hj : j = 0 := Fin.ext (congrArg (fun x : Label => x.2.1) he)
      subst j
      have en : entry n es 0 = (n, n) := rfl
      simp only [right, hub, en, Prod.mk.injEq, or_self] at he
      have hv : v = u := Fin.ext (by split_ifs at he <;> omega)
      exact ⟨t, by rw [hv]⟩)
    rwa [Fintype.card_fin] at a
  have close (u : Fin (n + 1)) (hu : u.val < n) (j : Col es) (i : Fin (width n)) :
      start u ≤ c (j, u, i) + n ∧ c (j, u, i) < start u + width n + n := by
    have hmin : start u ≤ c (0, u, i) := hidx u i
    have := base u i
    have := move u hu i j 0
    have := move u hu i 0 j
    omega
  let s (u : ℕ) := if hu : u < n + 1 then start ⟨u, hu⟩ else 0
  refine ⟨s, ?_⟩
  rintro ⟨x, y⟩ he
  obtain ⟨hx, hy, hne⟩ := h.ends (x, y) he
  simp only at hx hy hne
  let u : Fin (n + 1) := ⟨x, by omega⟩
  let v : Fin (n + 1) := ⟨y, by omega⟩
  let w : Fin (n + 1) := Fin.last n
  obtain ⟨l, hl', hel⟩ := List.getElem_of_mem he
  let j : Col es := ⟨l + 1, by omega⟩
  have en : entry n es j = (x, y) := by simpa [entry, j] using hel
  let H : Label := (true, j.val, n, 0)
  have ru (i : Fin (width n)) : right n es (j, u, i) = H := by simp [right, hub, en, u, H]
  have rv (i : Fin (width n)) : right n es (j, v, i) = H := by simp [right, hub, en, v, H]
  have wide (a b : Cell n es) (ha : right n es a = H) (hb : right n es b = H) :
      c b < c a + 3 * width n := by
    let rows (r : Fin 3) := if r = 0 then u else if r = 1 then v else w
    have hh := span hr a b (ha.trans hb.symm)
      (fun p : Fin 3 × Fin (width n) => (j, rows p.1, p.2)) (by
        rintro ⟨k, z, i⟩ hz
        rw [ha] at hz
        have hk : k = j := Fin.ext (congrArg (fun t : Label => t.2.1) hz)
        subst k
        simp only [right, hub, en, H, Prod.mk.injEq] at hz
        by_cases hzx : z.val = x
        · exact ⟨(0, i), by have : z = u := Fin.ext hzx; rw [this]; rfl⟩
        by_cases hzy : z.val = y
        · exact ⟨(1, i), by have : z = v := Fin.ext hzy; rw [this]; rfl⟩
        have hw' : z = w := Fin.ext (by simpa [hzx, hzy, w] using hz)
        exact ⟨(2, i), by rw [hw']; rfl⟩)
    simpa only [Fintype.card_prod, Fintype.card_fin] using hh
  have inj (z : Fin (n + 1)) : Function.Injective (fun i => c (j, z, i)) := by
    intro i k heq
    exact congrArg (fun t : Cell n es => t.2.2) ((hr (j,z,i) (j,z,k) rfl).1 heq)
  have diff (i k : Fin (width n)) : c (j, u, i) ≠ c (j, v, k) := by
    intro eq
    exact hne (congrArg (fun t : Cell n es => t.2.1.val)
      ((hr _ _ ((ru i).trans (rv k).symm)).1 eq))
  have top (z : Fin (n + 1)) (hz : z.val < n) : ∃ i, c (j, z, i) ≤ start z + n :=
    ⟨idx z, (move z hz _ j 0).le⟩
  simp only [s, show x < n + 1 by omega, show y < n + 1 by omega, ↓reduceDIte]
  rcases le_total (start u) (start v) with hle | hle
  · exact Or.inl (forced_gap hle _ _ (inj u) (inj v) diff (close u hx j) (close v hy j)
      (top u hx) fun i k => wide _ _ (ru i) (rv k))
  · exact Or.inr (forced_gap hle _ _ (inj v) (inj u) (fun i k => (diff k i).symm)
      (close v hy j) (close u hx j) (top v hy) fun i k => wide _ _ (rv i) (ru k))

-- Divide first by the error allowance. At the second division choose a common
-- origin so no row lies in the last unit of its bin.
private theorem rounding (h : Valid n es) (hs : Separated n es) : Proper es := by
  obtain ⟨s, hs⟩ := hs
  have hn : 0 < step n := by have := h.size; unfold step; omega
  let q (u : ℕ) := s u / step n
  let residues := (Finset.range n).image (fun u => q u % (n + 1))
  have hc : residues.card < (Finset.range (n + 1)).card := by
    exact lt_of_le_of_lt Finset.card_image_le (by simp)
  obtain ⟨k, hk, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [Finset.mem_range] at hk
  let z (u : ℕ) := q u + (n - k)
  have safe (u : ℕ) (hu : u < n) : z u % (n + 1) < n := by
    have hne : q u % (n + 1) ≠ k := fun e =>
      hmiss (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, e⟩)
    have hq : q u % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
    rw [show z u = q u + (n - k) from rfl, Nat.add_mod,
      Nat.mod_eq_of_lt (show n - k < n + 1 by omega)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  let f (u : ℕ) : Fin 3 := ⟨z u / (n + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have sep (u v : ℕ) (hu : u < n) (g : Gap n (s u) (s v)) : f u ≠ f v := by
    obtain ⟨lo, hi⟩ := g
    have l := Nat.div_le_div_right (c := step n) lo
    have r := Nat.div_le_div_right (c := step n) hi
    rw [period, Nat.add_mul_div_left _ _ hn] at l
    rw [period, mul_left_comm 2, Nat.add_div_right _ hn,
      Nat.add_mul_div_left _ _ hn] at r
    change q u + (n + 1) ≤ q v at l
    change q v ≤ q u + 2 * (n + 1) + 1 at r
    have ll : z u + (n + 1) ≤ z v := by unfold z; omega
    have rr : z v ≤ z u + 2 * (n + 1) + 1 := by unfold z; omega
    have l' := Nat.div_le_div_right (c := n + 1) ll
    rw [Nat.add_div_right _ (show 0 < n + 1 by omega)] at l'
    have r' : z v / (n + 1) < z u / (n + 1) + 3 := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < n + 1 by omega), Nat.add_mul, mul_comm (z u / (n + 1))]
      have := Nat.mod_add_div (z u) (n + 1)
      have := safe u hu
      omega
    intro heq
    have : z u / (n + 1) % 3 = z v / (n + 1) % 3 := congrArg Fin.val heq
    omega
  refine ⟨f, fun e he => ?_⟩
  rcases hs e he with g | g
  · exact sep _ _ (h.ends e he).1 g
  · exact (sep _ _ (h.ends e he).2.1 g).symm

private theorem correct (h : Valid n es) :
    intervalEdgeColorabilityBipartiteDec (bitEncode (instanceOf n es)) = true ↔ Proper es := by
  obtain ⟨hw, hf⟩ := graph_spec h
  simp only [intervalEdgeColorabilityBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    true_and, hf]
  exact ⟨fun hc => rounding h (separation h hc), schedule h⟩

open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyEncode)
open GraphColoring.Transducer (convF isPolyTime_convF)

private theorem rawNumber : PolyRaw number :=
  ⟨fun x => x ++ [true], polyAppend polyId (polyConst _), fun x => (number_encode x).symm⟩

private theorem rawArc {α : Type} [BitstringEncoding α] {n x y j u i : α → ℕ}
    (hn : PolyRaw n) (hx : PolyRaw x) (hy : PolyRaw y) (hj : PolyRaw j) (hu : PolyRaw u)
    (hi : PolyRaw i) : PolyRaw fun a =>
      (number (pin (n a) (j a) (u a) (i a)), number (hub (n a) (x a, y a) (j a) (u a))) := by
  have hpin := ((hu.pair hn).comp PolyRaw.natEq).ite hj (PolyRaw.const 0)
  have hhub := (PolyRaw.boolOp Bool.or ((hu.pair hx).comp PolyRaw.natEq)
    ((hu.pair hy).comp PolyRaw.natEq)).ite hn hu
  have hl := ((PolyRaw.const false).pair (hu.pair (hi.pair hpin))).comp rawNumber
  have hr := ((PolyRaw.const true).pair (hj.pair (hhub.pair (PolyRaw.const 0)))).comp rawNumber
  apply (hl.pair hr).congr
  intro a
  simp [pin, hub]

private abbrev Input := Bits × Bits × Edges

private theorem rawOutput : PolyRaw fun p : Input => output p.1.length p.2.1.length p.2.2 := by
  have hn : PolyRaw (fun p : Input => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw (fun p : Input => ((p.1.length, p.1.length) :: p.2.2)) :=
    (hn.pair hn).cons (PolyRaw.snd.comp PolyRaw.snd)
  have hu : PolyRaw (fun p : Input => List.range (p.1.length + 1)) := by
    have hp : PolyRaw (fun p : Input => false :: p.1) := (PolyRaw.const false).cons PolyRaw.fst
    exact hp.comp PolyRaw.rangeLength
  have hi : PolyRaw (fun p : Input => List.range p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.rangeLength
  unfold output
  apply PolyRaw.listFlatMapIdx he
  apply PolyRaw.listFlatMap (PolyRaw.fst.comp hu)
  apply PolyRaw.listMap (PolyRaw.fst.comp (PolyRaw.fst.comp hi))
  exact rawArc (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp hn)))
    (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))))
    (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd))))
    (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

private theorem transducer : ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ m es,
    F (encodeE m es) = bitEncode (instanceOf
      ((encodeE m es).length + (bitEncode (target m es)).length + 1)
      (GraphColoring.Hardness.gad m es)) := by
  obtain ⟨F, hF, hFe⟩ := rawOutput
  let pad (x : Bits) := (x ++ convF x) ++ [true]
  let text (x : Bits) := firstFrame (afterFrame (convF x))
  have hp : IsPolyTime pad := polyAppend (polyAppend polyId isPolyTime_convF) (polyConst _)
  have ht : IsPolyTime text := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  let q : Polynomial ℕ := Polynomial.C 6 * Polynomial.X * (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 2 * Polynomial.X
  have hw : IsPolyTime (fun x : Bits => List.replicate (width (pad x).length) false) := by
    simpa only [Function.comp_def, q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, width, period, step] using hp.comp (polySize q)
  have hb : IsPolyTime (fun x : Bits => bitEncode (bound (pad x).length)) := by
    have hs := hp.comp (polySize (Polynomial.C 10 * (q + Polynomial.X + Polynomial.C 1)))
    simp only [Function.comp_def, q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hs
    simp only [bound, BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
    exact polyAppend hs (polyConst [true])
  have hi := polyPack (hp.comp polyEncode) (polyPack (hw.comp polyEncode) ht)
  refine ⟨_, polyPack hb (hi.comp hF), ?_⟩
  intro m es
  let x := encodeE m es
  let a := pad x
  let b := List.replicate (width a.length) false
  let l := GraphColoring.Hardness.gad m es
  have et : text x = bitEncode l := by
    simp only [text, x, GraphColoring.Hardness.convF_encodeE, target, PolyRaw.encode_pair,
      afterFrame_delimit, firstFrame_delimit]
    rfl
  have el : a.length = x.length + (bitEncode (target m es)).length + 1 := by
    simp [a, pad, x, GraphColoring.Hardness.convF_encodeE, Nat.add_assoc]
  change delimit (bitEncode (bound a.length)) ++
    F (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ text x)) = _
  rw [et]
  change delimit (bitEncode (bound a.length)) ++ F (bitEncode (a, b, l)) = _
  rw [hFe]
  simp only [b, List.length_replicate, el]
  rfl

private theorem source (m : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    Valid ((encodeE m es).length + (bitEncode (target m es)).length + 1)
      (GraphColoring.Hardness.gad m es) ∧
    (col3Dec (encodeE m es) = true ↔ Proper (GraphColoring.Hardness.gad m es)) := by
  have hb' : ∀ e ∈ es, e.1 < m ∧ e.2 < m := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (GraphColoring.Hardness.gad_good m es m le_rfl hb').2
  have ht : ∀ e ∈ GraphColoring.Hardness.gad m es,
      e.1 < m + 3 * es.length ∧ e.2 < m + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨-, h₁, h₂, h₃, -⟩ := hg e he
    exact ⟨h₁, h₂, h₃⟩
  constructor
  · have he : m ≤ (encodeE m es).length := by simp [encodeE]
    have hs : (GraphColoring.Hardness.gad m es).length ≤ (bitEncode (target m es)).length := by
      apply (PolyRaw.length_le_encode_list _).trans
      simp only [target, PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
    have hl : ∀ (l : Edges) (k : ℕ),
        (GraphColoring.Hardness.gad k l).length = 6 * l.length := by
      intro l
      induction l with
      | nil => simp [GraphColoring.Hardness.gad]
      | cons e l ih =>
        intro k
        simp only [GraphColoring.Hardness.gad, List.length_append, ih,
          GraphColoring.Hardness.gadget, List.length_cons, List.length_nil]
        omega
    have := hl es m
    refine ⟨by omega, fun e he' => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := ht e he'
    exact ⟨by omega, by omega, h₃⟩
  · rw [col3Dec_encodeE_eq_true, and_iff_right hb',
      ← GraphColoring.Hardness.colorable_target_iff hb]
    exact colorable_iff_exists_colProper ht

/-- **SAT reduces to INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Sevast'janov (1990), as recorded by Casselgren and
Petrosyan (2021). -/
public theorem satDec_polyManyOneRed_intervalEdgeColorabilityBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intervalEdgeColorabilityBipartiteDec := by
  obtain ⟨F, hF, he⟩ := transducer
  refine ⟨F ∘ reduceCol, isPolyTime_reduceCol.comp hF, fun x => ?_⟩
  obtain ⟨m, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  obtain ⟨hv, hc⟩ := source m es hb
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he, correct hv, hc]

end MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite
