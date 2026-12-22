/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype

/-!
# Membership in NP for PARTITION INTO ISOMORPHIC SUBGRAPHS

Both vertex counts are binary. A certificate listing all vertices, or even one row per
copy of an edgeless pattern, can be exponentially long. Instead, an addition chain certifies
`q * m = n` and a partial bijection records only the vertices incident to pattern edges.
Its image lies among host edge endpoints. The partial bijection extends arbitrarily over
isolated vertices: copies need not be induced.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := ℕ × Pairs × List Row
private abbrev Inst := PartitionIntoIsomorphicSubgraphsInstance

/-! ### Certifying binary multiplication by addition -/

-- Each pair is either (1, m) or a sum of two pairs with strictly smaller first coordinates.
private def Chain (m : ℕ) (s : Pairs) : Prop :=
  ∀ p ∈ s, (p.1 = 1 ∧ p.2 = m) ∨ ∃ a ∈ s, ∃ b ∈ s,
    a.1 < p.1 ∧ b.1 < p.1 ∧ a.1 + b.1 = p.1 ∧ a.2 + b.2 = p.2

private theorem Chain.correct {m : ℕ} {s : Pairs} (h : Chain m s) {q n : ℕ}
    (hp : (q, n) ∈ s) : n = q * m := by
  induction q using Nat.strong_induction_on generalizing n with
  | ind q ih =>
    rcases h _ hp with ⟨rfl, rfl⟩ | ⟨a, ha, b, hb, h₁, h₂, h₃, h₄⟩
    · simp
    · change a.1 + b.1 = q at h₃
      change a.2 + b.2 = n at h₄
      rw [← h₄, ← h₃, Nat.add_mul, ih _ h₁ ha, ih _ h₂ hb]

private theorem Chain.extend {m : ℕ} {s : Pairs} (h : Chain m s) {a b : ℕ}
    (ha : (a, a * m) ∈ s) (hb : (b, b * m) ∈ s) (ha' : 0 < a) (hb' : 0 < b) :
    Chain m ((a + b, (a + b) * m) :: s) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact .inr ⟨_, List.mem_cons_of_mem _ ha, _, List.mem_cons_of_mem _ hb,
      Nat.lt_add_of_pos_right hb', Nat.lt_add_of_pos_left ha', rfl, (Nat.add_mul a b m).symm⟩
  rcases h p hp with h₁ | ⟨x, hx, y, hy, hxy⟩
  · exact .inl h₁
  · exact .inr ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem short_chain (m q : ℕ) (hq : 0 < q) :
    ∃ s : Pairs, Chain m s ∧ (1, 1 * m) ∈ s ∧ (q, q * m) ∈ s ∧ s.length ≤ 2 * q.size ∧
      ∀ p ∈ s, p.1 ≤ q ∧ p.2 ≤ q * m := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst q
      refine ⟨[(1, 1 * m)], ?_, by simp, by simp, ?_, ?_⟩
      · simp [Chain]
      · change 1 ≤ 2 * Nat.size 1
        decide
      · simp
    let k := q / 2
    have hk : 0 < k := by unfold k; omega
    have hd : k + k ≤ q := by unfold k; omega
    have hs : k.size.succ ≤ q.size := by
      have hn : Nat.bit false k ≠ 0 := by rw [Nat.bit_false]; dsimp; omega
      rw [← Nat.size_bit hn, Nat.bit_false]
      exact Nat.size_le_size (by dsimp; omega)
    obtain ⟨s, hc, h1, hkm, hl, hb⟩ := ih k (by omega) hk
    let d := (k + k, (k + k) * m)
    have hc' : Chain m (d :: s) := hc.extend hkm hkm hk hk
    have hb' : ∀ p ∈ d :: s, p.1 ≤ q ∧ p.2 ≤ q * m := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hd, Nat.mul_le_mul_right _ hd⟩
      · exact ⟨(hb _ hp).1.trans (by omega), (hb _ hp).2.trans (Nat.mul_le_mul_right _ (by omega))⟩
    have h1' := List.mem_cons_of_mem d h1
    rcases show q = k + k ∨ q = k + k + 1 by unfold k; omega with he | he
    · refine ⟨d :: s, hc', h1', ?_, by simp only [List.length_cons]; omega, hb'⟩
      rw [he]
      exact List.mem_cons_self
    · refine ⟨(q, q * m) :: d :: s, ?_, List.mem_cons_of_mem _ h1', List.mem_cons_self,
        by simp only [List.length_cons]; omega, ?_⟩
      · rw [he]
        exact hc'.extend (a := k + k) List.mem_cons_self h1' (by omega) (by decide)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨le_rfl, le_rfl⟩
        · exact hb' p hp

/-! ### Partial bijections on the non-isolated vertices -/

-- A row (k, u, v) sends pattern vertex u in copy k to host vertex v. If there is any
-- pattern edge, zero occurs and the occurring copy indices are closed under successor below q.
private def Table (i : Inst) (q : ℕ) (t : List Row) : Prop :=
  (∀ a ∈ t, a.1 < q ∧ a.2.1 < i.2.2.1 ∧ a.2.2 < i.1) ∧
  (∀ a ∈ t, ∀ b ∈ t, (a.1 = b.1 ∧ a.2.1 = b.2.1) ↔ a.2.2 = b.2.2) ∧
  (∀ _ ∈ i.2.2.2, ∃ a ∈ t, a.1 = 0) ∧
  (∀ a ∈ t, a.1 + 1 = q ∨ ∃ b ∈ t, a.1 + 1 = b.1) ∧
  ∀ a ∈ t, ∀ e ∈ i.2.2.2, ∃ b ∈ t, ∃ c ∈ t,
    b.1 = a.1 ∧ c.1 = a.1 ∧ b.2.1 = e.1 ∧ c.2.1 = e.2 ∧
      ∃ g ∈ i.2.1, (b.2.2 = g.1 ∧ c.2.2 = g.2) ∨ (b.2.2 = g.2 ∧ c.2.2 = g.1)

private def Check (i : Inst) (w : Cert) : Prop :=
  GraphColoring.WellFormed (i.1, i.2.1, i.1) ∧
  GraphColoring.WellFormed (i.2.2.1, i.2.2.2, i.2.2.1) ∧
  0 < w.1 ∧ (∃ p ∈ w.2.1, p.1 = w.1 ∧ p.2 = i.1) ∧
  Chain i.2.2.1 w.2.1 ∧ Table i w.1 w.2.2

private theorem Table.extend {i : Inst} {q : ℕ} {t : List Row} (h : Table i q t)
    (hn : i.1 = q * i.2.2.1) :
    ∃ f : Fin q × Fin i.2.2.1 ≃ Fin i.1, ∀ a ∈ t, ∀ k : Fin q, ∀ u : Fin i.2.2.1,
      a.1 = k.val → a.2.1 = u.val → (f (k, u)).val = a.2.2 := by
  classical
  let R := {a : Row // a ∈ t.toFinset}
  have mem (a : R) : a.val ∈ t := List.mem_toFinset.mp a.property
  let src : R → Fin q × Fin i.2.2.1 := fun a =>
    (⟨a.val.1, (h.1 _ (mem a)).1⟩, ⟨a.val.2.1, (h.1 _ (mem a)).2.1⟩)
  let dst : R → Fin i.1 := fun a => ⟨a.val.2.2, (h.1 _ (mem a)).2.2⟩
  have hs : Function.Injective src := by
    intro a b hab
    have h₁ : a.val.1 = b.val.1 := congrArg (fun z => z.1.val) hab
    have h₂ : a.val.2.1 = b.val.2.1 := congrArg (fun z => z.2.val) hab
    exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ ((h.2.1 _ (mem a) _ (mem b)).mp ⟨h₁, h₂⟩)))
  have hd : Function.Injective dst := by
    intro a b hab
    have h₃ : a.val.2.2 = b.val.2.2 := congrArg Fin.val hab
    obtain ⟨h₁, h₂⟩ := (h.2.1 _ (mem a) _ (mem b)).mpr h₃
    exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))
  let e : Fin q × Fin i.2.2.1 ≃ Fin i.1 := Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ src) dst (e.injective.comp hs) hd
  refine ⟨e.trans σ, fun a ha k u hk hu => ?_⟩
  let r : R := ⟨a, List.mem_toFinset.mpr ha⟩
  have hr : src r = (k, u) := Prod.ext (Fin.ext hk) (Fin.ext hu)
  rw [← hr]
  exact congrArg Fin.val (hσ r)

private theorem check_sound {i : Inst} {w : Cert} (h : Check i w) :
    WellFormed i ∧ PartitionIntoIsomorphicSubgraphsFeasible i := by
  obtain ⟨q, s, t⟩ := w
  obtain ⟨hg, hh, hq, ⟨⟨a, b⟩, hp, rfl, he⟩, hc, ht⟩ := h
  have hn : i.1 = a * i.2.2.1 := he.symm.trans (hc.correct hp)
  obtain ⟨f, hf⟩ := ht.extend hn
  obtain ⟨-, -, hz, hs, hed⟩ := ht
  have edges (k : Fin a) (e : ℕ × ℕ) (he : e ∈ i.2.2.2) (u v : Fin i.2.2.1)
      (hu : e.1 = u.val) (hv : e.2 = v.val) (hne : u ≠ v) :
      (Graph i).Adj (f (k, u)) (f (k, v)) := by
    have cover : ∀ j : ℕ, j < a → ∃ r ∈ t, r.1 = j := by
      intro j hj
      induction j with
      | zero => exact hz _ he
      | succ j ih =>
        obtain ⟨r, hr, hrj⟩ := ih (by omega)
        rcases hs _ hr with hend | ⟨d, hd, hdj⟩
        · omega
        · exact ⟨d, hd, by omega⟩
    obtain ⟨r, hr, hrk⟩ := cover k k.isLt
    obtain ⟨x, hx, y, hy, hxk, hyk, hxu, hyv, g, hg', hxy⟩ := hed _ hr e he
    refine ⟨fun h' => hne (congrArg Prod.snd (f.injective h')), ?_⟩
    change ((f (k, u)).val, (f (k, v)).val) ∈ i.2.1 ∨ ((f (k, v)).val, (f (k, u)).val) ∈ i.2.1
    rw [hf _ hx k u (hxk.trans hrk) (hxu.trans hu), hf _ hy k v (hyk.trans hrk) (hyv.trans hv)]
    rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by rw [h₁, h₂]; exact hg')
    · exact Or.inr (by rw [h₁, h₂]; exact hg')
  let P := fun v => (f.symm v).1
  refine ⟨⟨hg, hh, a, hq, hn⟩, a, hq, P, fun k => ?_⟩
  let φ : Fin i.2.2.1 → {v | P v = k} := fun u => ⟨f (k, u), by simp [P]⟩
  refine ⟨⟨φ, ?_⟩, ?_, ?_⟩
  · intro u v h
    apply SimpleGraph.induce_adj.mpr
    rcases h with ⟨hne, h | h⟩
    · exact edges k _ h u v rfl rfl hne
    · exact (edges k _ h v u rfl rfl hne.symm).symm
  · intro u v huv
    exact congrArg Prod.snd (f.injective (congrArg Subtype.val huv))
  · intro v
    refine ⟨(f.symm v.val).2, Subtype.ext ?_⟩
    change f (k, (f.symm v.val).2) = v.val
    have hk : (f.symm v.val).1 = k := v.property
    have he : (k, (f.symm v.val).2) = f.symm v.val := Prod.ext hk.symm rfl
    exact (congrArg f he).trans (f.apply_symm_apply v.val)

-- Combine the block homomorphisms into one bijection. When the pattern is empty we
-- choose just one copy, irrespective of the number supplied by the partition.
private theorem packing {i : Inst} (hf : PartitionIntoIsomorphicSubgraphsFeasible i) :
    ∃ q, 0 < q ∧ q ≤ i.1 + 1 ∧ i.1 = q * i.2.2.1 ∧
      ∃ f : Fin q × Fin i.2.2.1 ≃ Fin i.1, ∀ k u v, (Pattern i).Adj u v →
        (Graph i).Adj (f (k, u)) (f (k, v)) := by
  classical
  obtain ⟨q, hq, P, hP⟩ := hf
  choose φ hφ using hP
  let g : Fin q × Fin i.2.2.1 → Fin i.1 := fun z => (φ z.1 z.2).val
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨k, u⟩ ⟨l, v⟩ he
      have hk : P (g (k, u)) = k := (φ k u).property
      have hl : P (g (l, v)) = l := (φ l v).property
      have hkl := hk.symm.trans ((congrArg P he).trans hl)
      subst l
      exact Prod.ext rfl ((hφ k).1 (Subtype.ext he))
    · intro v
      obtain ⟨u, hu⟩ := (hφ (P v)).2 ⟨v, rfl⟩
      exact ⟨(P v, u), congrArg Subtype.val hu⟩
  let f := Equiv.ofBijective g hbij
  have hn : i.1 = q * i.2.2.1 := by simpa using (Fintype.card_congr f).symm
  by_cases hm : i.2.2.1 = 0
  · have h0 : i.1 = 0 := by simp [hn, hm]
    refine ⟨1, by decide, by omega, by simp [hm, h0], Fintype.equivOfCardEq (by simp [hm, h0]),
      fun _ u => ?_⟩
    have := u.isLt
    omega
  have hb := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hm)
  exact ⟨q, hq, by omega, hn, f, fun k _ _ h => SimpleGraph.induce_adj.mp ((φ k).map_adj h)⟩

private theorem short_table {i : Inst} (hw : WellFormed i) {q : ℕ} (hq : 0 < q)
    (f : Fin q × Fin i.2.2.1 ≃ Fin i.1)
    (hf : ∀ k u v, (Pattern i).Adj u v → (Graph i).Adj (f (k, u)) (f (k, v))) :
    ∃ t, Table i q t ∧ t.length ≤ 2 * i.2.1.length := by
  classical
  let S := Finset.univ.filter fun z : Fin q × Fin i.2.2.1 => ∃ v, (Pattern i).Adj z.2 v
  let row := fun z : Fin q × Fin i.2.2.1 => (z.1.val, z.2.val, (f z).val)
  let t := S.toList.map row
  have hm (a : Row) : a ∈ t ↔ ∃ z ∈ S, row z = a := by simp [t]
  have entry (k : Fin q) {u v} (huv : (Pattern i).Adj u v) : row (k, u) ∈ t :=
    (hm _).mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩, rfl⟩
  have edge (e) (he : e ∈ i.2.2.2) : ∃ u v, (Pattern i).Adj u v ∧ u.val = e.1 ∧ v.val = e.2 := by
    obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 _ he
    exact ⟨⟨_, hu⟩, ⟨_, hv⟩, ⟨fun h => hne (congrArg Fin.val h), .inl he⟩, rfl, rfl⟩
  refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨z, -, rfl⟩ := (hm _).mp ha
    exact ⟨z.1.isLt, z.2.isLt, (f z).isLt⟩
  · intro a ha b hb
    obtain ⟨x, -, rfl⟩ := (hm _).mp ha
    obtain ⟨y, -, rfl⟩ := (hm _).mp hb
    exact ⟨fun h => congrArg (fun z => (f z).val) (Prod.ext (Fin.ext h.1) (Fin.ext h.2)),
      fun h => by obtain rfl := f.injective (Fin.ext h); exact ⟨rfl, rfl⟩⟩
  · intro e he
    obtain ⟨u, v, ha, -, -⟩ := edge e he
    exact ⟨_, entry ⟨0, hq⟩ ha, rfl⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := (hm _).mp ha
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hz).2
    rcases Nat.eq_or_lt_of_le z.1.isLt with he | hl
    · exact .inl he
    · exact .inr ⟨_, entry ⟨z.1.val + 1, hl⟩ hv, rfl⟩
  · intro a ha e he
    obtain ⟨z, -, rfl⟩ := (hm _).mp ha
    obtain ⟨u, v, huv, hu, hv⟩ := edge e he
    refine ⟨_, entry z.1 huv, _, entry z.1 huv.symm, rfl, rfl, hu, hv, ?_⟩
    rcases (hf z.1 _ _ huv).2 with h | h
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
    have hcard : S.card ≤ ends.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun z => (f z).val) _
        (Fin.val_injective.comp f.injective).injOn
      intro z hz
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hz).2
      apply List.mem_toFinset.mpr
      rcases (hf z.1 _ _ hv).2 with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
      · exact List.mem_append_right _ (List.mem_map_of_mem h)
    simpa [t, ends, two_mul] using hcard.trans (List.toFinset_card_le ends)

/-! ### Polynomial-time checks on decoded fields

A view extracts a payload, not necessarily its canonical encoding. A test need only be
correct on decodable inputs; the final verifier checks decodability separately. Under a
bounded quantifier we pack the context and one list entry into a new pair.
-/

section Tests

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private def View (f : A → B) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ s a, bitDecode s = some a → bitDecode (F s) = some (f a)

private def Test (p : A → Prop) : Prop :=
  ∃ F : List Bool → Bool, IsPolyTime F ∧
    ∀ s a, bitDecode s = some a → (F s = true ↔ p a)

private theorem View.root : View (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem View.const (n : ℕ) : View (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem View.left {f : A → B × D} (h : View f) : View fun a => (f a).1 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun s a ha => (decode_pair_fields (hf s a ha)).1⟩

private theorem View.right {f : A → B × D} (h : View f) : View fun a => (f a).2 := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun s a ha => (decode_pair_fields (hf s a ha)).2⟩

private theorem pack_decode {s t : List Bool} {a : A} {b : B}
    (ha : bitDecode s = some a) (hb : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [ha, hb]

private theorem Test.both {p r : A → Prop} (hp : Test p) (hr : Test r) :
    Test fun x => p x ∧ r x := by
  obtain ⟨_, hF, hf⟩ := hp
  obtain ⟨_, hG, hg⟩ := hr
  refine ⟨_, IsPolyTime.combine Bool.and hF hG, fun s a ha => ?_⟩
  rw [Bool.and_eq_true, hf s a ha, hg s a ha]

private theorem Test.either {p r : A → Prop} (hp : Test p) (hr : Test r) :
    Test fun x => p x ∨ r x := by
  obtain ⟨_, hF, hf⟩ := hp
  obtain ⟨_, hG, hg⟩ := hr
  refine ⟨_, IsPolyTime.combine Bool.or hF hG, fun s a ha => ?_⟩
  rw [Bool.or_eq_true, hf s a ha, hg s a ha]

private theorem Test.iff {p r : A → Prop} (hp : Test p) (hr : Test r) :
    Test fun x => p x ↔ r x := by
  obtain ⟨_, hF, hf⟩ := hp
  obtain ⟨_, hG, hg⟩ := hr
  refine ⟨_, IsPolyTime.combine (· == ·) hF hG, fun s a ha => ?_⟩
  rw [beq_iff_eq, Bool.eq_iff_iff, hf s a ha, hg s a ha]

private theorem View.lt {f g : A → ℕ} (h : View f) (k : View g) :
    Test fun a => f a < g a := by
  obtain ⟨_, hF, hf⟩ := h
  obtain ⟨_, hG, hg⟩ := k
  refine ⟨_, polyNatLt hF hG, fun s a ha => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]

private theorem View.eq {f g : A → ℕ} (h : View f) (k : View g) :
    Test fun a => f a = g a := by
  obtain ⟨_, hF, hf⟩ := h
  obtain ⟨_, hG, hg⟩ := k
  refine ⟨_, polyNatEq hF hG, fun s a ha => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (hf s a ha), Option.some.inj (hg s a ha)]

private theorem View.add {f g l : A → ℕ} (h : View f) (k : View g) (j : View l) :
    Test fun a => f a + g a = l a := by
  obtain ⟨_, hF, hf⟩ := h
  obtain ⟨_, hG, hg⟩ := k
  obtain ⟨_, hL, hl⟩ := j
  refine ⟨_, polyNatAdd hF hG hL, fun s a ha => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (hf s a ha), Option.some.inj (hg s a ha),
    Option.some.inj (hl s a ha)]

private theorem View.all {l : A → List B} {p : A → B → Prop} (h : View l)
    (k : Test (fun z : A × B => p z.1 z.2)) : Test fun a => ∀ b ∈ l a, p a b := by
  classical
  obtain ⟨L, hL, hl⟩ := h
  obtain ⟨F, hF, hf⟩ := k
  let P := fun x y => F (delimit x ++ y)
  have hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hF
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := P) hP hid hL, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (p a b)) (hl s a ha) ?_]
  · simp
  · intro y b hb
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hf _ (a, b) (pack_decode ha hb)

private theorem View.any {l : A → List B} {p : A → B → Prop} (h : View l)
    (k : Test (fun z : A × B => p z.1 z.2)) : Test fun a => ∃ b ∈ l a, p a b := by
  classical
  obtain ⟨L, hL, hl⟩ := h
  obtain ⟨F, hF, hf⟩ := k
  let P := fun x y => F (delimit x ++ y)
  have hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hF
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := P) hP hid hL, fun s a ha => ?_⟩
  rw [anyF_decode (Q := fun b => decide (p a b)) (hl s a ha) ?_]
  · simp
  · intro y b hb
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hf _ (a, b) (pack_decode ha hb)

-- Check the edge list with the graph-colouring verifier, using each vertex as its
-- own colour. This checks duplicates and reversed edges even on noncanonical inputs.
open GraphColoring.Verification in
private theorem identity_coloring (n : ℕ) (es : Pairs) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, fun h => ?_⟩
  have hr : recs es es = es.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map es id
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, hr,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, -⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · apply List.Pairwise.imp_of_mem _ h.1
    intro a b ha hb hab
    apply (pairOk_iff ..).mpr
    refine ⟨fun he => hab (Prod.ext he.1 he.2), ?_, id, id, id, id⟩
    intro he
    have eq : (a.2, a.1) = b := Prod.ext he.2 he.1
    exact (h.2 a ha).2.2.2 (eq.symm ▸ hb)

private theorem View.graph {n : A → ℕ} {es : A → Pairs} (hn : View n) (he : View es) :
    Test fun a => GraphColoring.WellFormed (n a, es a, n a) := by
  obtain ⟨N, hN, hn⟩ := hn
  obtain ⟨E, hE, he⟩ := he
  have h := (polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, h, fun s a ha => ?_⟩
  have hd := pack_decode (hn s a ha) (pack_decode (he s a ha) (hn s a ha))
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, hd, he s a ha,
    identity_coloring]

private theorem View.up {f : A → B} (h : View f) : View fun z : A × D => f z.1 := by
  obtain ⟨_, hF, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hF, fun _ _ ha => hf _ _ (decode_pair_fields ha).1⟩

end Tests

private theorem testChain : Test (fun z : Inst × Cert => Chain z.1.2.2.1 z.2.2.1) := by
  have r := View.root (A := Inst × Cert)
  have s := r.right.right.left
  have m := r.left.right.right.left
  have p := (View.root (A := (Inst × Cert) × ℕ × ℕ)).right
  have a := (View.root (A := ((Inst × Cert) × ℕ × ℕ) × ℕ × ℕ)).right
  have b := (View.root (A := (((Inst × Cert) × ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ)).right
  unfold Chain
  refine s.all ?_
  refine Test.either ((p.left.eq (.const 1)).both (p.right.eq m.up)) ?_
  refine s.up.any ?_
  refine s.up.up.any ?_
  exact (a.up.left.lt p.up.up.left).both <| (b.left.lt p.up.up.left).both <|
    (a.up.left.add b.left p.up.up.left).both (a.up.right.add b.right p.up.up.right)

private theorem testTable : Test (fun z : Inst × Cert => Table z.1 z.2.1 z.2.2.2) := by
  have r := View.root (A := Inst × Cert)
  have t := r.right.right.right
  have q := r.right.left
  have n := r.left.left
  have m := r.left.right.right.left
  have es := r.left.right.right.right
  have gs := r.left.right.left
  have a := (View.root (A := (Inst × Cert) × Row)).right
  have b := (View.root (A := ((Inst × Cert) × Row) × Row)).right
  unfold Table
  refine Test.both (t.all ?_) (Test.both (t.all ?_) (Test.both (es.all ?_)
    (Test.both (t.all ?_) (t.all ?_))))
  · exact (a.left.lt q.up).both ((a.right.left.lt m.up).both (a.right.right.lt n.up))
  · refine t.up.all ?_
    exact ((a.up.left.eq b.left).both (a.up.right.left.eq b.right.left)).iff
      (a.up.right.right.eq b.right.right)
  · refine t.up.any ?_
    exact (View.root (A := ((Inst × Cert) × ℕ × ℕ) × Row)).right.left.eq (.const 0)
  · refine Test.either (a.left.add (.const 1) q.up) (t.up.any ?_)
    exact a.up.left.add (.const 1) b.left
  · refine es.up.all ?_
    refine t.up.up.any ?_
    refine t.up.up.up.any ?_
    let Ctx := ((Inst × Cert) × Row) × ℕ × ℕ
    have e := (View.root (A := Ctx)).right
    have x := (View.root (A := Ctx × Row)).right
    have y := (View.root (A := (Ctx × Row) × Row)).right
    have g := (View.root (A := ((Ctx × Row) × Row) × ℕ × ℕ)).right
    refine Test.both (x.up.left.eq a.up.up.up.left) <| Test.both (y.left.eq a.up.up.up.left) <|
      Test.both (x.up.right.left.eq e.up.up.left) <| Test.both (y.right.left.eq e.up.up.right) <|
      gs.up.up.up.up.any ?_
    exact ((x.up.up.right.right.eq g.left).both (y.up.right.right.eq g.right)).either
      ((x.up.up.right.right.eq g.right).both (y.up.right.right.eq g.left))

private theorem testCheck : Test (fun z : Inst × Cert => Check z.1 z.2) := by
  have r := View.root (A := Inst × Cert)
  have p := (View.root (A := (Inst × Cert) × ℕ × ℕ)).right
  unfold Check
  refine Test.both (r.left.left.graph r.left.right.left) <|
    Test.both (r.left.right.right.left.graph r.left.right.right.right) <|
    Test.both ((View.const 0).lt r.right.left) <|
    Test.both (r.right.right.left.any ?_) (testChain.both testTable)
  exact (p.left.eq r.right.left.up).both (p.right.eq r.left.left.up)

/-! ### Certificate size and the bit-string verifier -/

private theorem check_complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : PartitionIntoIsomorphicSubgraphsFeasible i) :
    ∃ w, Check i w ∧ (bitEncode w).length ≤ 100 * (x.length + 2) ^ 2 := by
  obtain ⟨q, hq, hqn, hn, f, hadj⟩ := packing hf
  obtain ⟨s, hc, -, hs, hls, hbs⟩ := short_chain i.2.2.1 q hq
  obtain ⟨t, ht, hlt⟩ := short_table hw hq f hadj
  refine ⟨(q, s, t), ⟨hw.1, hw.2.1, hq, ⟨_, hs, rfl, hn.symm⟩, hc, ht⟩, ?_⟩
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  obtain ⟨hnx, hrest⟩ := decode_pair_fields hx
  obtain ⟨hmx, -⟩ := decode_pair_fields (decode_pair_fields hrest).2
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  have hn' := size_decodeNat_le (firstFrame x)
  have hm' := size_decodeNat_le (firstFrame (afterFrame (afterFrame x)))
  rw [Option.some.inj hnx] at hn'
  rw [Option.some.inj hmx] at hm'
  have hq' : q.size ≤ x.length + 2 := by
    apply Nat.size_le.mpr
    have hpow : i.1 < 2 ^ (x.length + 1) := Nat.size_le.mp (by omega)
    rw [pow_succ]
    have : 0 < 2 ^ (x.length + 1) := by positivity
    omega
  have hS := length_encode_list_le (3 * (x.length + 2) + 1) s (by
    intro p hp
    obtain ⟨ha, hb⟩ := hbs p hp
    have hsa := Nat.size_le_size ha
    have hsb := Nat.size_le_size (hb.trans hn.ge)
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega)
  have hsm : i.2.2.1.size ≤ x.length + 2 := hm'.trans (by omega)
  have hsn : i.1.size ≤ x.length + 2 := by omega
  have hT := length_encode_list_le (5 * (x.length + 2) + 2) t (by
    intro a ha
    obtain ⟨hk, hu, hv⟩ := ht.1 _ ha
    have hsk := (Nat.size_le_size hk.le).trans hq'
    have hsu := (Nat.size_le_size hu.le).trans hsm
    have hsv := (Nat.size_le_size hv.le).trans hsn
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++ bitEncode a.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega)
  have hS' := hS.trans (Nat.mul_le_mul_right _ (hls.trans (Nat.mul_le_mul_left _ hq')))
  have hT' := hT.trans (Nat.mul_le_mul_right _ (hlt.trans (Nat.mul_le_mul_left _ hE)))
  change (delimit (bitEncode q) ++ (delimit (bitEncode s) ++ bitEncode t)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hS', hT', hq', Nat.zero_le x.length, Nat.zero_le (x.length ^ 2)]

private theorem verifier : ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨F, hF, hf⟩ := testCheck
  let V := fun z : List Bool × List Bool => (bitDecode (α := Inst) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && F (delimit z.1 ++ z.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hes := polyDecodable_list hpair
    have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hes (polyDecodable_prod polyDecodable_nat hes))
    have hc : PolyDecodable Cert := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hes (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpair)))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hW := polyAfterFrame.comp hu
    have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hX) (hc _ hW))
      ((polyPack hX hW).comp hF)
    refine polyFromRaw h ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, hf _ (i, c) (pack_decode hx hw)]

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS, in the non-induced (`H`-factor) form, belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoIsomorphicSubgraphs_mem_NP :
    partitionIntoIsomorphicSubgraphsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.X + Polynomial.C 2) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [partitionIntoIsomorphicSubgraphsDec, hx, hv]
  | some i =>
    simp only [partitionIntoIsomorphicSubgraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hc, hl⟩ := check_complete hx hw hf
      exact ⟨bitEncode w, by simpa using hl, (hv _ _).mpr ⟨_, _, hx, bitDecode_bitEncode w, hc⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv _ _).mp hw
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
