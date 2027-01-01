/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.LowerLinks
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

private theorem witness_size {i : UpwardPlanarityTestingInstance} (hk : k ≤ 2 * i.2.length + 3)
    (l : Fin k → ℕ) (lt : ∀ v, l v < i.1 + 3) (F : Fin k → Fin k → Fin k → Prop) :
    (bitEncode (witness l F)).length ≤ budget.eval (bitEncode i).length := by
  let m := 2 * (bitEncode i).length + 3
  have hm : k ≤ m := by
    have := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    unfold m
    omega
  have labels : (bitEncode (List.ofFn l)).length ≤ m * (2 * m + 1) := by
    refine (PolyRaw.length_encode_list_le _ m ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm))
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    refine (PolyRaw.length_encode_nat_mono (lt v).le).trans
      ((PolyRaw.length_encode_add_le i.1 3).trans ?_)
    change (bitEncode i.1).length + 2 + 1 ≤ m
    have := PolyRaw.length_encode_fst_le i
    unfold m
    omega
  have faces : (bitEncode (triples F)).length ≤ m * (m * m) * (2 * (5 * m + 2) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (5 * m + 2) ?_).trans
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
    refine (PolyRaw.length_encode_list_le _ (m * (2 * m + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_append]; exact Nat.add_le_add n₁ n₂))
    intro d hd
    exact (List.mem_append.mp hd).elim (h₁ d) (h₂ d)
  simp only [witness, PolyRaw.encode_pair, List.length_append, length_delimit, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  unfold m at labels faces rows
  omega

/-! ## Polynomial-time tests on decoded data -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem poly_accepts : PolyRaw (fun p => decide (accepts p)) := by
  -- Expose the bounded quantifiers as loops over labels, arcs and rank rows.
  let b (P : Prop) := decide P
  have allRange (n : ℕ) (P : ℕ → Prop) :
      b (∀ i < n, P i) = (List.range n).all (fun i => b (P i)) :=
    Bool.eq_iff_iff.mpr (by simp [b])
  have anyRange (n : ℕ) (P : ℕ → Prop) :
      b (∃ i < n, P i) = (List.range n).any (fun i => b (P i)) :=
    Bool.eq_iff_iff.mpr (by simp [b])
  have allList {α : Type} (l : List α) (P : α → Prop) :
      b (∀ i ∈ l, P i) = l.all (fun i => b (P i)) :=
    Bool.eq_iff_iff.mpr (by simp [b])
  have anyList {α : Type} (l : List α) (P : α → Prop) :
      b (∃ i ∈ l, P i) = l.any (fun i => b (P i)) :=
    Bool.eq_iff_iff.mpr (by simp [b])
  have conj (P Q : Prop) : b (P ∧ Q) = (b P && b Q) := by simp [b]
  have disj (P Q : Prop) : b (P ∨ Q) = (b P || b Q) := by simp [b]
  have neg (P : Prop) : b (¬P) = (!b P) := by simp [b]
  have imp (P Q : Prop) : b (P → Q) = (!b P || b Q) := by simp [b, imp_iff_not_or]
  have lt (x y : ℕ) : b (x < y) = decide (x < y) := decide_eq_decide.mpr Iff.rfl
  have le (x y : ℕ) : b (x ≤ y) = decide (x ≤ y) := decide_eq_decide.mpr Iff.rfl
  change PolyRaw (fun p => b (accepts p))
  simp only [accepts, Valid, Ranked, lowerStep, Edge, Corner, Fin.forall_iff, Fin.exists_iff,
    exists_prop, Fin.mk_lt_mk, Fin.mk.injEq, ne_eq, ← List.dedup_eq_self]
  simp only [allRange, anyRange, allList, anyList, conj, disj, neg, imp, lt, le]
  dsimp only [b]
  fun_prop

/-- The bounded extension characterization implies NP membership for the bitstring language. -/
public theorem memNP_of_extension
    (h : ∀ i, WellFormed i → (UpwardPlanarityTestingFeasible i ↔ Extension i)) :
    upwardPlanarityTestingDec ∈ NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UpwardPlanarityTestingFeasible i)
    ?_ ?_ ?_ ?_ ?_ poly_accepts ?_ budget ?_
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · intro x
    cases hx : bitDecode (α := UpwardPlanarityTestingInstance) x <;>
      simp [upwardPlanarityTestingDec, hx]
  · intro i c hc
    obtain ⟨hw, ext⟩ := sound (of_decide_eq_true hc)
    exact ⟨hw, (h i hw).mpr ext⟩
  · rintro i ⟨hw, feasible⟩
    obtain ⟨k, hk, F, o, p, r, l, ord, low, inj, lt, arcs⟩ := (h i hw).mp feasible
    exact ⟨witness l F, decide_eq_true (complete hw hk ord low inj lt arcs), witness_size hk l lt F⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
