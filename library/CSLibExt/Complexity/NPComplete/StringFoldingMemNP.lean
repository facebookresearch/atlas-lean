/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StringFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cubic string folding belongs to NP

Translate the walk so that its first residue is at `(n,n,n)`. Each coordinate then lies
between `0` and `2n`. The certificate gives three coordinate columns and two columns of
indices for `K` distinct contacts. Column lookups are total, with arbitrary defaults: the
checks concern the resulting walk and contacts, not the representation of these tables.

Both checks compare all pairs of indices. To avoid iterating up to an untrusted binary bound,
the verifier scans a supplied list containing zero and closed under successor below the bound.
Thus even on malformed certificates, the loops are bounded by the actual number of frames.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StringFolding

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open StatMech.Lattice

private abbrev Columns := List ℕ × List ℕ × List ℕ
private abbrev Certificate := List ℕ × Columns × List ℕ × List ℕ

private theorem not_or_iff_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

/-! ### Checking all pairs below a binary bound -/

private def sweep (P : ℕ → ℕ → Bool) (n : ℕ) (l : List ℕ) : Bool :=
  decide (0 ∈ l) && l.all fun i =>
    (!decide (i + 1 < n) || decide (i + 1 ∈ l)) &&
      (!decide (i < n) || l.all fun j => !decide (j < n) || P i j)

private theorem sweep_iff (P : ℕ → ℕ → Bool) (n : ℕ) (l : List ℕ) : sweep P n l = true ↔
    (∀ i < n, i ∈ l) ∧ 0 ∈ l ∧ ∀ i j, i < n → j < n → P i j = true := by
  simp only [sweep, Bool.and_eq_true, List.all_eq_true, not_or_iff_imp, decide_eq_true_eq]
  constructor
  · rintro ⟨hz, h⟩
    have cover (i : ℕ) (hi : i < n) : i ∈ l := by
      induction i with
      | zero => exact hz
      | succ i ih => exact (h i (ih (by omega))).1 hi
    exact ⟨cover, hz, fun i j hi hj => (h i (cover i hi)).2 hi j (cover j hj) hj⟩
  · rintro ⟨cover, hz, h⟩
    exact ⟨hz, fun i _ => ⟨cover _, fun hi j _ hj => h i j hi hj⟩⟩

/-! ### Geometry and contact tests -/

private def column (p : Columns) (k : Fin 3) : List ℕ :=
  if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2

private def point (p : Columns) (i : ℕ) : Site 3 := fun k => (column p k).getD i 0

private def same (p : Columns) (i j : ℕ) (k : Fin 3) :=
  decide ((column p k).getD i 0 = (column p k).getD j 0)

private def stepOne (p : Columns) (i j : ℕ) (k : Fin 3) : Bool :=
  let a := (column p k).getD i 0
  let b := (column p k).getD j 0
  decide (a + 1 = b) || decide (b + 1 = a)

private def nearby (p : Columns) (i j : ℕ) : Bool :=
  (stepOne p i j 0 && same p i j 1 && same p i j 2) ||
  (same p i j 0 && stepOne p i j 1 && same p i j 2) ||
  (same p i j 0 && same p i j 1 && stepOne p i j 2)

private theorem nearby_iff (p : Columns) (i j : ℕ) : nearby p i j = true ↔
    (hypercubicLattice 3).Adj (point p i) (point p j) := by
  have h (k : Fin 3) : stepOne p i j k = true ↔ (point p i k - point p j k).natAbs = 1 := by
    simp only [stepOne, Bool.or_eq_true, decide_eq_true_eq, point]
    omega
  have e (k : Fin 3) : same p i j k = true ↔ (point p i k - point p j k).natAbs = 0 := by
    simp only [same, decide_eq_true_eq, point]
    omega
  rw [hypercubicLattice_adj, Fin.sum_univ_three]
  simp only [nearby, Bool.or_eq_true, Bool.and_eq_true, h, e]
  omega

private def walk (p : Columns) (i j : ℕ) : Bool :=
  (!(same p i j 0 && same p i j 1 && same p i j 2) || decide (i = j)) &&
    (!decide (j = i + 1) || nearby p i j)

private theorem folding_iff {s : List ℕ} {f : Fin s.length → Site 3} : IsFolding 3 s f ↔
    Function.Injective f ∧ ∀ i j : Fin s.length, j.val = i.val + 1 →
      (hypercubicLattice 3).Adj (f i) (f j) := by
  have aux (t : List Bool) (h : t.length = s.length) :
      HPFolding.IsFolding 3 t (f ∘ Fin.cast h) ↔
        Function.Injective f ∧ ∀ i j : Fin s.length, j.val = i.val + 1 →
          (hypercubicLattice 3).Adj (f i) (f j) := by
    unfold HPFolding.IsFolding
    generalize t.length = n at h ⊢
    subst n
    rfl
  exact aux _ _

private def path (p : Columns) (s : List ℕ) (i : Fin s.length) := point p i.val

private theorem walk_iff (p : Columns) (s : List ℕ) :
    (∀ i j, i < s.length → j < s.length → walk p i j = true) ↔ IsFolding 3 s (path p s) := by
  have eq (i j : ℕ) : (same p i j 0 && same p i j 1 && same p i j 2) = true ↔
      point p i = point p j := by
    simp only [same, Bool.and_eq_true, decide_eq_true_eq, funext_iff, point, Nat.cast_inj]
    exact ⟨fun ⟨⟨h₀, h₁⟩, h₂⟩ k => by fin_cases k <;> assumption,
      fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩
  rw [folding_iff]
  simp only [walk, Bool.and_eq_true, not_or_iff_imp, eq, decide_eq_true_eq, nearby_iff]
  constructor
  · intro h
    exact ⟨fun i j e => Fin.ext ((h _ _ i.isLt j.isLt).1 e),
      fun i j => (h _ _ i.isLt j.isLt).2⟩
  · rintro ⟨hinj, h⟩ i j hi hj
    exact ⟨fun e => congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ e), h ⟨i, hi⟩ ⟨j, hj⟩⟩

private def ends (t : List ℕ × List ℕ) (r : ℕ) := (t.1.getD r 0, t.2.getD r 0)

private def contact (s : List ℕ) (p : Columns) (a b : ℕ) : Bool :=
  decide (a < s.length) && decide (b < s.length) && decide (a + 1 < b) &&
    decide (s.getD a 0 = s.getD b 0) && nearby p a b

private def marked (s : List ℕ) (p : Columns) (t : List ℕ × List ℕ) (r q : ℕ) : Bool :=
  let a := ends t r
  contact s p a.1 a.2 && (!decide (a = ends t q) || decide (r = q))

private theorem contact_iff (s : List ℕ) (p : Columns) (a b : ℕ) : contact s p a b = true ↔
    ∃ e : ↥(contacts 3 s (path p s)), (e.val.1.val, e.val.2.val) = (a, b) := by
  classical
  simp only [contact, Bool.and_eq_true, decide_eq_true_eq, nearby_iff]
  constructor
  · rintro ⟨⟨⟨⟨ha, hb⟩, hlt⟩, he⟩, hadj⟩
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at he
    exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he, hadj⟩⟩, rfl⟩
  · rintro ⟨⟨⟨i, j⟩, h⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, hlt, he, hadj⟩ := Finset.mem_filter.mp h
    rw [List.getD_eq_get _ _ i, List.getD_eq_get _ _ j]
    exact ⟨⟨⟨⟨i.isLt, j.isLt⟩, hlt⟩, he⟩, hadj⟩

private theorem marked_iff (s : List ℕ) (p : Columns) (t : List ℕ × List ℕ) (K : ℕ) :
    (∀ i j, i < K → j < K → marked s p t i j = true) ↔
      ∃ f : Fin K ↪ ↥(contacts 3 s (path p s)),
        ∀ i, ((f i).val.1.val, (f i).val.2.val) = ends t i.val := by
  simp only [marked, Bool.and_eq_true, not_or_iff_imp, decide_eq_true_eq, contact_iff, Prod.mk.eta]
  constructor
  · intro h
    choose f hf using fun i : Fin K => (h _ _ i.isLt i.isLt).1
    refine ⟨⟨f, fun i j e => Fin.ext ((h _ _ i.isLt j.isLt).2 ?_)⟩, hf⟩
    rw [← hf, ← hf, e]
  · rintro ⟨f, hf⟩ i j hi hj
    refine ⟨⟨f ⟨i, hi⟩, hf _⟩, fun he => ?_⟩
    have e := (hf ⟨i, hi⟩).trans (he.trans (hf ⟨j, hj⟩).symm)
    have eq : f ⟨i, hi⟩ = f ⟨j, hj⟩ :=
      Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2))
    exact congrArg Fin.val (f.injective eq)

/-! ### Verifier and soundness -/

private def check (q : StringFoldingInstance × Certificate) : Bool :=
  let s := q.1.1
  let K := q.1.2
  let l := q.2.1
  let p := q.2.2.1
  let t := q.2.2.2
  decide (0 < K) && sweep (walk p) s.length l && sweep (marked s p t) K l

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [sweep, walk, marked, ends, contact, nearby, stepOne, same, column]
  fun_prop

private theorem sound (x : StringFoldingInstance) (w : Certificate)
    (hv : check (x, w) = true) : WellFormed x ∧ StringFoldingFeasible 3 x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, sweep_iff, walk_iff, marked_iff] at hv
  obtain ⟨⟨hk, -, -, hw⟩, -, -, f, -⟩ := hv
  refine ⟨hk, _, hw, ?_⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding f

/-! ### A small witness -/

private theorem lookup_table {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem encode_path {s : List ℕ} {f : Fin s.length → Site 3} (hf : IsFolding 3 s f) :
    ∃ g : Fin 3 → Fin s.length → ℕ, (∀ k i, g k i ≤ 2 * s.length) ∧
      ∀ i j k, (g k i : ℤ) - g k j = f i k - f j k := by
  let o : Site 3 := if h : 0 < s.length then f ⟨0, h⟩ else 0
  have bound (k : Fin 3) (i : Fin s.length) : (f i k - o k).natAbs ≤ i.val := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => simp [o, hi]
    | succ i ih =>
      have hi' : i < s.length := by omega
      have ha := (folding_iff.mp hf).2 ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
      rw [hypercubicLattice_adj] at ha
      have hk : (f ⟨i, hi'⟩ k - f ⟨i + 1, hi⟩ k).natAbs ≤ 1 :=
        (Finset.single_le_sum (f := fun j => (f ⟨i, hi'⟩ j - f ⟨i + 1, hi⟩ j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_eq ha
      specialize ih hi'
      dsimp only at ih ⊢
      omega
  let g (k : Fin 3) (i : Fin s.length) := (f i k - o k + s.length).toNat
  have hg (k : Fin 3) (i : Fin s.length) : (g k i : ℤ) = f i k - o k + s.length := by
    have := bound k i
    unfold g
    omega
  refine ⟨g, fun k i => ?_, fun i j k => ?_⟩
  · have := bound k i
    have := hg k i
    omega
  · rw [hg, hg]
    omega

private def positions {n : ℕ} (g : Fin 3 → Fin n → ℕ) : Columns :=
  (List.ofFn (g 0), List.ofFn (g 1), List.ofFn (g 2))

private theorem translate {s : List ℕ} {f : Fin s.length → Site 3} (hf : IsFolding 3 s f)
    {g : Fin 3 → Fin s.length → ℕ}
    (hg : ∀ i j k, (g k i : ℤ) - g k j = f i k - f j k) :
    IsFolding 3 s (path (positions g) s) ∧
      contacts 3 s (path (positions g) s) = contacts 3 s f := by
  have hc (k : Fin 3) : column (positions g) k = List.ofFn (g k) := by
    fin_cases k <;> rfl
  have diff (i j : Fin s.length) (k : Fin 3) :
      path (positions g) s i k - path (positions g) s j k = f i k - f j k := by
    simp only [path, point, hc, lookup_table, hg]
  have adj (i j : Fin s.length) :
      (hypercubicLattice 3).Adj (path (positions g) s i) (path (positions g) s j) ↔
      (hypercubicLattice 3).Adj (f i) (f j) := by
    simp only [hypercubicLattice_adj, diff]
  obtain ⟨hinj, hstep⟩ := folding_iff.mp hf
  refine ⟨folding_iff.mpr ⟨?_, fun i j e => (adj i j).mpr (hstep i j e)⟩, ?_⟩
  · intro i j he
    apply hinj
    funext k
    rw [← sub_eq_zero, ← diff, he, sub_self]
  · ext e
    simp only [contacts, Finset.mem_filter, adj]

private def cert {n K : ℕ} (g : Fin 3 → Fin n → ℕ) (a b : Fin K → ℕ) : Certificate :=
  (List.range (max n K + 1), positions g, List.ofFn a, List.ofFn b)

-- In the witness built by `complete`, each list has at most M entries, all below M.
-- If each encoded list takes at most B bits, the nested pairs take at most 15B + 7.
private noncomputable def witnessBound : Polynomial ℕ :=
  let M : Polynomial ℕ := (Polynomial.X + 1) ^ 2
  Polynomial.C 15 * (M * (Polynomial.C 2 * M + 1)) + Polynomial.C 7

private theorem cert_length {n K m : ℕ} {g : Fin 3 → Fin n → ℕ} {a b : Fin K → ℕ}
    (hg : ∀ k i, g k i ≤ 2 * n) (ha : ∀ i, a i < n) (hb : ∀ i, b i < n)
    (hn : n ≤ m) (hK : K ≤ n * n) :
    (bitEncode (cert g a b)).length ≤ witnessBound.eval m := by
  let M := (m + 1) ^ 2
  have hm : 2 * n < M := by unfold M; nlinarith
  have hk : K < M := by unfold M; nlinarith [Nat.mul_le_mul hn hn]
  have hl : max n K + 1 ≤ M := by omega
  have ht {d : ℕ} {v : Fin d → ℕ} (hd : d ≤ M) (hv : ∀ i, v i < M) :
      (bitEncode (List.ofFn v)).length ≤ M * (2 * M + 1) := by
    apply bounded_nat_list_encode_length_le _ _ (by simpa using hd)
    simpa using hv
  have hr := bounded_nat_list_encode_length_le (List.range (max n K + 1)) M
    (by simpa using hl) (fun i hi => (List.mem_range.mp hi).trans_le hl)
  have hg' (k : Fin 3) := ht (v := g k) (by omega) (fun i => (hg k i).trans_lt hm)
  have ha' := ht (v := a) hk.le (fun i => (ha i).trans (by omega))
  have hb' := ht (v := b) hk.le (fun i => (hb i).trans (by omega))
  have h₀ := hg' 0
  have h₁ := hg' 1
  have h₂ := hg' 2
  simp only [cert, positions, PolyRaw.encode_pair, List.length_append, length_delimit,
    witnessBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 15 * (M * (2 * M + 1)) + 7
  omega

private theorem complete (x : StringFoldingInstance)
    (h : WellFormed x ∧ StringFoldingFeasible 3 x) :
    ∃ w : Certificate, check (x, w) = true ∧
      (bitEncode w).length ≤ witnessBound.eval (bitEncode x).length := by
  obtain ⟨s, K⟩ := x
  obtain ⟨hw, f, hfold, hK⟩ := h
  obtain ⟨g, hbound, hg⟩ := encode_path hfold
  obtain ⟨hwalk, heq⟩ := translate hfold hg
  obtain ⟨e⟩ : Nonempty (Fin K ↪ ↥(contacts 3 s (path (positions g) s))) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe,
      heq] using hK)
  let a (i : Fin K) := (e i).val.1.val
  let b (i : Fin K) := (e i).val.2.val
  have hk : K ≤ s.length * s.length := by
    have h := Fintype.card_le_of_embedding (e.trans (Function.Embedding.subtype _))
    simpa only [Fintype.card_fin, Fintype.card_prod] using h
  have hn := decoded_fst_list_length_le (bitDecode_bitEncode (s, K))
  refine ⟨cert g a b, ?_, cert_length hbound (fun i => (e i).val.1.isLt)
    (fun i => (e i).val.2.isLt) hn hk⟩
  simp only [check, cert, Bool.and_eq_true, decide_eq_true_eq, sweep_iff, walk_iff, marked_iff,
    List.mem_range]
  refine ⟨⟨hw, by omega, by omega, hwalk⟩, by omega, by omega, e, fun i => ?_⟩
  rw [ends, lookup_table, lookup_table]

/-- **STRING FOLDING (cubic lattice) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem stringFolding_mem_NP :
    stringFoldingDec 3 ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hc₂ := polyCanonical_prod hc hc
  have hd₂ := polyDecodable_prod hd hd
  refine mem_NP_of_polyRaw (polyCanonical_prod hc polyCanonical_nat)
    (polyDecodable_prod hd polyDecodable_nat)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_prod hc hc₂) hc₂))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_prod hd hd₂) hd₂))
    ?_ polyCheck sound witnessBound complete
  intro x
  cases hx : bitDecode (α := StringFoldingInstance) x <;> simp [stringFoldingDec, hx]

end MetaMathlibExt.Complexity.NPComplete.StringFolding
