/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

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

/-! ### Polynomial-time checks on decoded fields -/

-- Using the edge list as its own colour pairs tests well-formedness of either graph.
private theorem testGraph {A : Type} [enc : BitstringEncoding A] {n : A → ℕ} {es : A → Pairs}
    (hn : Reads n) (he : Reads es) : Checks fun a => GraphColoring.WellFormed (n a, es a, n a) := by
  obtain ⟨P, hp, hP⟩ := Checks.colour hn he he
  refine ⟨P, hp, fun h => (hP h).trans ?_⟩
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, InducedPath.ok_self⟩

private theorem testCheck : Checks (fun z : Inst × Cert => Check z.1 z.2) := by
  have i := (Reads.self (α := Inst × Cert)).fst
  unfold Check
  apply Checks.and (testGraph i.fst i.snd.fst)
  apply Checks.and (testGraph i.snd.snd.fst i.snd.snd.snd)
  simp only [Chain, Table, iff_iff_implies_and_implies]
  repeat' first
    | apply Checks.all | apply Checks.any | apply Checks.or | apply Checks.and | apply Checks.imp
    | apply Checks.lt | apply Checks.eq | apply Decoded.Reads.add
    | apply Reads.fst | apply Reads.snd | exact Reads.self | apply Reads.const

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
  have hS := length_bitEncode_list_le (l := s) (m := 3 * (x.length + 2) + 1) (by
    intro p hp
    obtain ⟨ha, hb⟩ := hbs p hp
    have hsa := Nat.size_le_size ha
    have hsb := Nat.size_le_size (hb.trans hn.ge)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega)
  have hsm : i.2.2.1.size ≤ x.length + 2 := hm'.trans (by omega)
  have hsn : i.1.size ≤ x.length + 2 := by omega
  have hT := length_bitEncode_list_le (l := t) (m := 5 * (x.length + 2) + 2) (by
    intro a ha
    obtain ⟨hk, hu, hv⟩ := ht.1 _ ha
    have hsk := (Nat.size_le_size hk.le).trans hq'
    have hsu := (Nat.size_le_size hu.le).trans hsm
    have hsv := (Nat.size_le_size hv.le).trans hsn
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega)
  have hS' := hS.trans (Nat.mul_le_mul_right _ (hls.trans (Nat.mul_le_mul_left _ hq')))
  have hT' := hT.trans (Nat.mul_le_mul_right _ (hlt.trans (Nat.mul_le_mul_left _ hE)))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hS', hT', hq', Nat.zero_le x.length, Nat.zero_le (x.length ^ 2)]

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS, in the non-induced (`H`-factor) form, belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoIsomorphicSubgraphs_mem_NP :
    partitionIntoIsomorphicSubgraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hes := polyDecodable_list hp
  have hi : PolyDecodable Inst := polyDecodable_prod hn
    (polyDecodable_prod hes (polyDecodable_prod hn hes))
  have hc : PolyDecodable Cert := polyDecodable_prod hn
    (polyDecodable_prod hes (polyDecodable_list (polyDecodable_prod hn hp)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ PartitionIntoIsomorphicSubgraphsFeasible i)
    hi hc (Polynomial.C 100 * (Polynomial.X + Polynomial.C 2) ^ 2) (fun x => ?_)
    testCheck (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [partitionIntoIsomorphicSubgraphsDec, hx]
  · obtain ⟨w, hc, hl⟩ := check_complete hx hg.1 hg.2
    exact ⟨w, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
