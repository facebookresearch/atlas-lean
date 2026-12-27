/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.LowerLinks
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.Digraph.Distance

/-!
# Checking an ordered triangular extension

The certificate lists the labels in order, the faces, and rows of ranks. For each target in a
link, one row must give a decreasing step from every other vertex of the link. The same test
on lower neighbors uses steps in either direction. Shortest path distances supply both kinds
of rows. The verifier never enumerates the isolated vertices of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces Relation
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Rows := List (List ℕ)
private abbrev Faces := List (ℕ × ℕ × ℕ)
private abbrev Cert := List ℕ × Faces × Rows

variable {k : ℕ}

/-- At each center `x` and target `z` in its link, a row certifies descent toward `z`. -/
private def Ranked (T : Rows) (E : Fin k → Fin k → Prop) (R : Fin k → Fin k → Fin k → Prop) :=
  ∀ x z, E x z → ∃ d ∈ T, ∀ y, E x y → y = z ∨
    ∃ w, E x w ∧ R x y w ∧ d.getD w.val 0 < d.getD y.val 0

private theorem Ranked.reach {T : Rows} {E : Fin k → Fin k → Prop}
    {R : Fin k → Fin k → Fin k → Prop} (h : Ranked T E R)
    {x y z} (hy : E x y) (hz : E x z) : ReflTransGen (R x) y z := by
  obtain ⟨d, _, step⟩ := h x z hz
  induction y using WellFounded.induction (measure (fun i : Fin k => d.getD i.val 0)).wf with
  | h y ih =>
    rcases step y hy with rfl | ⟨w, hw, e, lt⟩
    · exact .refl
    · exact .head e (ih w lt hw)

/-- Use `Digraph.edist` in each link, writing zero for unreachable entries. -/
private noncomputable def distances (R : Fin k → Fin k → Fin k → Prop) : Rows :=
  (Finset.univ : Finset (Fin k × Fin k)).toList.map fun p =>
    List.ofFn fun y => ((⟨R p.1⟩ : Digraph (Fin k)).edist y p.2).toNat

private theorem ranked_of_reach {T : Rows} (E : Fin k → Fin k → Prop)
    (R : Fin k → Fin k → Fin k → Prop) (sub : distances R ⊆ T)
    (closed : ∀ x y w, R x y w → E x w)
    (reach : ∀ x y z, E x y → E x z → ReflTransGen (R x) y z) : Ranked T E R := by
  intro x z hz
  let G : Digraph (Fin k) := ⟨R x⟩
  let d := List.ofFn fun y => (G.edist y z).toNat
  refine ⟨d, sub (List.mem_map.mpr ⟨(x, z), by simp, rfl⟩), fun y hy => ?_⟩
  obtain ⟨n, hn, he⟩ := Digraph.exists_reachesIn_edist (G := G) (reach x y z hy hz)
  cases n with
  | zero => exact .inl (Digraph.reachesIn_zero.mp hn)
  | succ n =>
    obtain ⟨w, e, hw⟩ := Digraph.reachesIn_succ.mp hn
    refine .inr ⟨w, closed x y w e, e, ?_⟩
    have hle := ENat.toNat_le_toNat hw.edist_le (by simp)
    simpa only [d, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left w.isLt,
      dite_eq_left y.isLt, Option.getD_some, he, ENat.toNat_natCast, Nat.lt_succ_iff] using hle

private def lowerStep (F : Fin k → Fin k → Fin k → Prop) (x y z : Fin k) :=
  y < x ∧ z < x ∧ (F x y z ∨ F x z y)

/-- The finite conditions on the labels, faces, and rank rows. The positions of the input
endpoints certify acyclicity, and connected lower links imply the labeling axiom. -/
private def Valid (i : UpwardPlanarityTestingInstance) (k : ℕ) (l : Fin k → ℕ)
    (F : Fin k → Fin k → Fin k → Prop) (T : Rows) : Prop :=
  i.2.Nodup ∧ (∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1) ∧ k ≤ 2 * i.2.length + 3 ∧
  (∀ x y z, F x y z → F y z x) ∧ (∀ x y z, F x y z → x ≠ y) ∧
  (∀ x y z w, F x y z → F x y w → z = w) ∧ (∀ x y, Edge F x y → Edge F y x) ∧
  Ranked T (Edge F) F ∧ Ranked T (fun x y => Edge F x y ∧ y < x) (lowerStep F) ∧
  (∃ o p r, F o p r ∧ ∀ x, (∃ y, Edge F x y) → ¬ Corner o p r x →
    (∃ y, Edge F x y ∧ y < x) ∧ ∃ z, Edge F x z ∧ x < z) ∧
  (∀ x y, l x = l y → x = y) ∧ (∀ x, l x < i.1 + 3) ∧
  ∀ e ∈ i.2, ∃ x y, l x = e.1 ∧ l y = e.2 ∧ x < y ∧ Edge F x y

private def accepts (p : UpwardPlanarityTestingInstance × Cert) : Prop :=
  Valid p.1 p.2.1.length (fun x => p.2.1.getD x.val 0)
    (fun x y z => (x.val, y.val, z.val) ∈ p.2.2.1) p.2.2.2

private theorem sound {i : UpwardPlanarityTestingInstance} {k : ℕ} {l : Fin k → ℕ}
    {F : Fin k → Fin k → Fin k → Prop} {T : Rows} (h : Valid i k l F T) :
    WellFormed i ∧ Extension i := by
  obtain ⟨nd, ends, size, rot, ne, uq, rev, star, low, ⟨o, p, r, out, mixed⟩, inj, lt, arcs⟩ := h
  have L : LowerLinks F := fun _ _ _ hy hz iy iz => low.reach ⟨hy, iy⟩ ⟨hz, iz⟩
  have S : Sphere F :=
    ⟨@rot, @ne, @uq, @rev, fun _ _ _ hy hz => star.reach hy hz, L.label rot ne rev⟩
  refine ⟨⟨nd, ends, ?_⟩, k, size, F, o, p, r, l, ⟨S, out, @mixed⟩, L, @inj, lt, arcs⟩
  have path {u v} (a : TransGen (Graph i).Adj u v) :
      ∃ x y, l x = u.val ∧ l y = v.val ∧ x < y := by
    induction a with
    | single e =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := arcs _ e
      exact ⟨x, y, hx, hy, hxy⟩
    | tail _ e ih =>
      obtain ⟨x, y, hx, hy, hxy⟩ := ih
      obtain ⟨w, z, hw, hz, hwz, -⟩ := arcs _ e
      obtain rfl := inj y w (hy.trans hw.symm)
      exact ⟨x, z, hx, hz, hxy.trans hwz⟩
  intro v cycle
  obtain ⟨x, y, hx, hy, hxy⟩ := path cycle
  exact hxy.ne (inj x y (hx.trans hy.symm))

/-- Enumerate the oriented faces, keeping only their position numbers. -/
private noncomputable def triples (F : Fin k → Fin k → Fin k → Prop) : Faces := by
  classical
  exact (Finset.univ.filter fun p : Fin k × Fin k × Fin k => F p.1 p.2.1 p.2.2).toList.map
    fun p => (p.1.val, p.2.1.val, p.2.2.val)

private noncomputable def witness (l : Fin k → ℕ) (F : Fin k → Fin k → Fin k → Prop) : Cert :=
  (List.ofFn l, triples F, distances F ++ distances (lowerStep F))

private theorem complete {i : UpwardPlanarityTestingInstance} (hw : WellFormed i)
    (hk : k ≤ 2 * i.2.length + 3) {F : Fin k → Fin k → Fin k → Prop} {o p r : Fin k}
    (ord : Ordered F o p r) (low : LowerLinks F) {l : Fin k → ℕ} (inj : Function.Injective l)
    (lt : ∀ x, l x < i.1 + 3)
    (arcs : ∀ e ∈ i.2, ∃ x y, l x = e.1 ∧ l y = e.2 ∧ x < y ∧ Edge F x y) :
    accepts (i, witness l F) := by
  have faces : (fun x y z : Fin k => (x.val, y.val, z.val) ∈ triples F) = F := by
    funext x y z
    simp [triples, ← Fin.ext_iff]
  have labels : (fun x : Fin k => (List.ofFn l).getD x.val 0) = l := by
    funext x
    simp [List.getD_eq_getElem?_getD, x.isLt]
  unfold accepts witness
  dsimp only
  rw [List.length_ofFn, faces, labels]
  refine ⟨hw.1, hw.2.1, hk, @ord.rot, @ord.ne, @ord.unique, @ord.rev, ?_, ?_,
    ⟨o, p, r, ord.outer, @ord.mixed⟩, @inj, lt, arcs⟩
  · exact ranked_of_reach _ _ (fun _ h => List.mem_append_left _ h)
      (fun _ _ _ f => ord.rev ⟨_, ord.rot (ord.rot f)⟩) (@ord.star)
  · refine ranked_of_reach _ _ (fun _ h => List.mem_append_right _ h) ?_
      (fun x y z hy hz => low x y z hy.1 hz.1 hy.2 hz.2)
    rintro x y w ⟨-, hw, f | f⟩
    · exact ⟨ord.rev ⟨_, ord.rot (ord.rot f)⟩, hw⟩
    · exact ⟨⟨y, f⟩, hw⟩

/-! ## Size of a certificate -/

private theorem distances_size (R : Fin k → Fin k → Fin k → Prop) {m : ℕ} (hk : k ≤ m) :
    (distances R).length ≤ m * m ∧
    ∀ d ∈ distances R, (bitEncode d).length ≤ m * (2 * m + 1) := by
  constructor
  · simpa [distances] using Nat.mul_le_mul hk hk
  intro d hd
  obtain ⟨⟨x, z⟩, -, rfl⟩ := List.mem_map.mp hd
  apply bounded_nat_list_encode_length_le _ _ (by simpa)
  intro n hn
  obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hn
  let G : Digraph (Fin k) := ⟨R x⟩
  change (G.edist y z).toNat < m
  by_cases h : ReflTransGen G.Adj y z
  · obtain ⟨n, -, he⟩ := Digraph.exists_reachesIn_edist h
    have hh := Digraph.edist_lt_card h
    rw [he, Nat.card_fin] at hh
    rw [he, ENat.toNat_natCast]
    exact lt_of_lt_of_le (by exact_mod_cast hh : n < k) hk
  · rw [Digraph.edist_eq_top.mpr h, ENat.toNat_top]
    exact lt_of_le_of_lt (Nat.zero_le y.val) (y.isLt.trans_le hk)

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let m := C 2 * X + C 3
  let row := m * (C 2 * m + 1)
  let faces := m * (m * m) * (C 2 * (C 5 * m + C 2) + 1)
  C 2 * row + 1 + (C 2 * faces + 1 + (m * m + m * m) * (C 2 * row + 1))

private theorem witness_size {i : UpwardPlanarityTestingInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hk : k ≤ 2 * i.2.length + 3)
    (l : Fin k → ℕ) (lt : ∀ v, l v < i.1 + 3) (F : Fin k → Fin k → Fin k → Prop) :
    (bitEncode (witness l F)).length ≤ budget.eval x.length := by
  let m := 2 * x.length + 3
  have hm : k ≤ m := by
    have := decoded_snd_list_length_le hx
    unfold m
    omega
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
    have he : decodeNat a = i.1 := Option.some.inj ha
    rw [← he, List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le a
    omega
  have labels : (bitEncode (List.ofFn l)).length ≤ m * (2 * m + 1) := by
    refine (list_nat_encode_length_le _ m ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm))
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    apply Nat.size_le.mpr
    have hb := Nat.lt_size_self i.1
    have hp : 2 ^ (i.1.size + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
    rw [pow_add] at hp
    have := lt v
    omega
  have faces : (bitEncode (triples F)).length ≤ m * (m * m) * (2 * (5 * m + 2) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (5 * m + 2) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨⟨u, v, w⟩, -, rfl⟩ := List.mem_map.mp ha
      have small (j : Fin k) : j.val.size ≤ m := Nat.size_le.mpr
        ((j.isLt.trans_le hm).trans Nat.lt_two_pow_self)
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      have := small u
      have := small v
      have := small w
      omega
    · classical
      simp only [triples, List.length_map, Finset.length_toList]
      apply (Finset.card_filter_le _ _).trans
      simpa using Nat.mul_le_mul hm (Nat.mul_le_mul hm hm)
  obtain ⟨n₁, h₁⟩ := distances_size F hm
  obtain ⟨n₂, h₂⟩ := distances_size (lowerStep F) hm
  have rows : (bitEncode (distances F ++ distances (lowerStep F))).length ≤
      (m * m + m * m) * (2 * (m * (2 * m + 1)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (m * (2 * m + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_append]; exact Nat.add_le_add n₁ n₂))
    intro d hd
    exact (List.mem_append.mp hd).elim (h₁ d) (h₂ d)
  simp only [witness, PolyRaw.encode_pair, List.length_append, length_delimit, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  unfold m at labels faces rows
  omega

/-! ## Polynomial-time tests on decoded data -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A predicate with a raw polynomial-time Boolean test. -/
private def Fast (P : α → Prop) := ∃ f : α → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ P a

variable {P Q : α → Prop}

private theorem Fast.congr (h : Fast P) (e : ∀ a, P a ↔ Q a) : Fast Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ h

private theorem Fast.and (hp : Fast P) (hq : Fast Q) : Fast fun a => P a ∧ Q a := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, PolyRaw.boolOp Bool.and hf hg, fun a => by simp [ef, eg]⟩

private theorem Fast.not (hp : Fast P) : Fast fun a => ¬ P a := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, PolyRaw.boolOp (fun b _ => !b) hf hf, fun a => by simp [← ef]⟩

private theorem Fast.imp (hp : Fast P) (hq : Fast Q) : Fast fun a => P a → Q a :=
  (hp.and hq.not).not.congr fun a => by simp

private theorem Fast.or (hp : Fast P) (hq : Fast Q) : Fast fun a => P a ∨ Q a :=
  (hp.not.imp hq).congr fun a => by tauto

private theorem Fast.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast fun a => f a = g a :=
  ⟨_, (hf.pair hg).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private theorem Fast.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast fun a => f a < g a :=
  ⟨_, (hf.pair hg).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

/-- `PolyRaw.listFlatMap` can list a bit for every failed test. -/
private theorem Fast.all {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast fun q : α × β => p q.1 q.2) : Fast fun a => ∀ b ∈ l a, p a b := by
  obtain ⟨f, hf, ef⟩ := hp
  have bad := PolyRaw.listFlatMap (f := fun a b => if f (a, b) then [] else [true]) hl
    (hf.ite PolyRaw.nil (PolyRaw.const [true]))
  refine (Fast.eq (bad.comp PolyRaw.length) (PolyRaw.const 0)).congr fun a => ?_
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [ef]

private theorem Fast.ex {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast fun q : α × β => p q.1 q.2) : Fast fun a => ∃ b ∈ l a, p a b :=
  (Fast.all (p := fun a b => ¬p a b) hl hp.not).not.congr fun a => by simp

private theorem Fast.allPos {l : α → List ℕ} {p : α → ℕ → Prop} (hl : PolyRaw l)
    (hp : Fast fun q : α × ℕ => p q.1 q.2) : Fast fun a => ∀ b < (l a).length, p a b :=
  (Fast.all (p := p) (hl.comp PolyRaw.rangeLength) hp).congr fun _ => by simp

private theorem Fast.exPos {l : α → List ℕ} {p : α → ℕ → Prop} (hl : PolyRaw l)
    (hp : Fast fun q : α × ℕ => p q.1 q.2) : Fast fun a => ∃ b < (l a).length, p a b :=
  (Fast.ex (p := p) (hl.comp PolyRaw.rangeLength) hp).congr fun _ => by simp

private theorem Fast.nodup {l : α → List (ℕ × ℕ)} (hl : PolyRaw l) :
    Fast fun a => (l a).Nodup := by
  obtain ⟨test, ht, et⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  have raw : PolyRaw (fun es : List (ℕ × ℕ) => test (bitEncode es)) :=
    ⟨_, polyBit ht, fun _ => rfl⟩
  exact ⟨_, hl.comp raw, fun a => et _ _ (bitDecode_bitEncode (l a))⟩

private theorem rawFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  h.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  h.comp PolyRaw.snd

private theorem rawLength {f : α → List β} (h : PolyRaw f) : PolyRaw fun a => (f a).length :=
  h.comp PolyRaw.length

private theorem rawBound {l : α → List β} (h : PolyRaw l) :
    PolyRaw fun a => 2 * (l a).length + 3 :=
  ((h.append h).comp PolyRaw.length |>.comp PolyRaw.succ |>.comp PolyRaw.succ
    |>.comp PolyRaw.succ).congr fun _ => by simp [two_mul, Nat.add_assoc]

private theorem rawPlusThree {f : α → ℕ} (h : PolyRaw f) : PolyRaw fun a => f a + 3 :=
  ((h.comp PolyRaw.succ).comp PolyRaw.succ).comp PolyRaw.succ

private theorem rawEntry {l : α → List ℕ} {f : α → ℕ} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw fun a => (l a).getD (f a) 0 := by
  have head : PolyRaw (fun r : List ℕ => r.headD 0) := by
    refine ⟨firstFrame, polyFirstFrame, ?_⟩
    rintro (_ | ⟨n, ns⟩)
    · rfl
    · simp [PolyRaw.encode_cons]
  refine (((hl.pair hf).comp PolyRaw.dropTakeOne).comp head).congr fun a => ?_
  simp [List.headD_eq_head?_getD, List.head?_take, List.getD_eq_getElem?_getD]

private theorem Fast.face {f : α → Faces} {x y z : α → ℕ} (hf : PolyRaw f)
    (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    Fast fun a => (x a, y a, z a) ∈ f a := by
  have h := Fast.ex (p := fun a t => x a = t.1 ∧ y a = t.2.1 ∧ z a = t.2.2) hf
    ((Fast.eq (PolyRaw.fst.comp hx) (rawFst PolyRaw.snd)).and
      ((Fast.eq (PolyRaw.fst.comp hy) (rawFst (rawSnd PolyRaw.snd))).and
        (Fast.eq (PolyRaw.fst.comp hz) (rawSnd (rawSnd PolyRaw.snd)))))
  exact h.congr fun a => by simp [Prod.exists, eq_comm]

end

set_option maxHeartbeats 1200000 in
-- Each bounded quantifier adds another projection to the context of every inner test.
private theorem fast_accepts : Fast accepts := by
  unfold accepts
  simp only [Valid, Ranked, lowerStep, Edge, Corner, Fin.forall_iff, Fin.exists_iff, exists_prop,
    Fin.mk_lt_mk, Fin.mk.injEq, ne_eq, ← not_lt]
  with_reducible repeat' first
    | exact PolyRaw.id
    | apply rawFst
    | apply rawSnd
    | apply Fast.and
    | apply Fast.or
    | apply Fast.not
    | apply Fast.allPos
    | apply Fast.exPos
    | apply Fast.all
    | apply Fast.ex
    | apply Fast.imp
    | apply Fast.face
    | apply Fast.eq
    | apply Fast.lt
    | apply Fast.nodup
    | apply rawEntry
    | apply rawBound
    | apply rawPlusThree
    | apply rawLength

/-- The bounded extension characterization implies NP membership for the bitstring language. -/
public theorem memNP_of_extension
    (h : ∀ i, WellFormed i → (UpwardPlanarityTestingFeasible i ↔ Extension i)) :
    upwardPlanarityTestingDec ∈ NP := by
  obtain ⟨test, ht, et⟩ := fast_accepts
  have hc : PolyCanonical (UpwardPlanarityTestingInstance × Cert) := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hd : PolyDecodable (UpwardPlanarityTestingInstance × Cert) := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have pack : PolyRaw (fun z : List Bool × List Bool => delimit z.1 ++ z.2) :=
    (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)).append PolyRaw.snd
  have verify := pack.comp (PolyRaw.of_bits (PolyRaw.decodeElim hc hd ht false))
  refine ⟨budget, _, verify.isPolyTime, fun x => ?_⟩
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq
      (α := UpwardPlanarityTestingInstance) (β := Cert),
    undelimit_delimit, Option.bind_some, upwardPlanarityTestingDec]
  cases hx : bitDecode (α := UpwardPlanarityTestingInstance) x with
  | none => simp
  | some i =>
    simp only [Option.bind_some, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, feasible⟩
      obtain ⟨k, hk, F, o, p, r, l, ord, low, inj, lt, arcs⟩ := (h i hw).mp feasible
      refine ⟨bitEncode (witness l F), witness_size hx hk l lt F, ?_⟩
      simpa [et] using complete hw hk ord low inj lt arcs
    · rintro ⟨w, -, hw⟩
      cases he : bitDecode (α := Cert) w with
      | none => simp [he] at hw
      | some c =>
        have ok : accepts (i, c) := by simpa [he, et] using hw
        obtain ⟨wf, ext⟩ := sound ok
        exact ⟨wf, (h i wf).mpr ext⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
