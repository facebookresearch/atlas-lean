/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StringFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open StatMech.Lattice

private abbrev Bits := List Bool

private def pack (a b : Bits) := delimit a ++ b

private theorem not_or_iff_imp (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

/-! ### Checking all pairs below a binary bound -/

private def occurs (i : ℕ) (r : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) (encodeNat i) r

private def every (P : Bits → ℕ → Bool) (u r : Bits) : Bool :=
  allF (fun a b => P a (decodeNat b)) u r

private def inner (P : Bits → ℕ → ℕ → Bool) (v : Bits) (j : ℕ) : Bool :=
  !decide (j < decodeNat (firstFrame v)) ||
    P (afterFrame (afterFrame v)) (decodeNat (firstFrame (afterFrame v))) j

private def outer (P : Bits → ℕ → ℕ → Bool) (u : Bits) (i : ℕ) : Bool :=
  let n := firstFrame u
  let r := firstFrame (afterFrame u)
  let c := afterFrame (afterFrame u)
  (!decide (i + 1 < decodeNat n) || occurs (i + 1) r) &&
    (!decide (i < decodeNat n) || every (inner P) (pack n (pack (encodeNat i) c)) r)

private def sweep (P : Bits → ℕ → ℕ → Bool) (n c r : Bits) : Bool :=
  occurs 0 r && every (outer P) (pack n (pack r c)) r

private theorem occurs_iff {r : Bits} {l : List ℕ} (hr : bitDecode r = some l) (i : ℕ) :
    occurs i r = true ↔ i ∈ l := by
  unfold occurs
  rw [anyF_decode hr (Q := fun j => decide (i = j)) (by
    intro b j hb
    rw [decode_encodeNat, show decodeNat b = j from Option.some.inj hb])]
  simp [List.any_eq_true]

private theorem every_iff {r : Bits} {l : List ℕ} (hr : bitDecode r = some l)
    (P : Bits → ℕ → Bool) (u : Bits) : every P u r = true ↔ ∀ i ∈ l, P u i = true := by
  unfold every
  rw [allF_decode hr (Q := P u) (by
    intro b j hb
    rw [show decodeNat b = j from Option.some.inj hb]), List.all_eq_true]

private theorem sweep_iff {r : Bits} {l : List ℕ} (hr : bitDecode r = some l)
    (P : Bits → ℕ → ℕ → Bool) (d c : Bits) : sweep P d c r = true ↔
      (∀ i < decodeNat d, i ∈ l) ∧ 0 ∈ l ∧
      ∀ i j, i < decodeNat d → j < decodeNat d → P c i j = true := by
  simp only [sweep, outer, inner, Bool.and_eq_true, every_iff hr, occurs_iff hr, not_or_iff_imp,
    decide_eq_true_eq, pack, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  constructor
  · rintro ⟨hz, h⟩
    have cover (i : ℕ) (hi : i < decodeNat d) : i ∈ l := by
      induction i with
      | zero => exact hz
      | succ i ih => exact (h i (ih (by omega))).1 hi
    exact ⟨cover, hz, fun i j hi hj => (h i (cover i hi)).2 hi j (cover j hj) hj⟩
  · rintro ⟨cover, hz, h⟩
    exact ⟨hz, fun i _ => ⟨cover _, fun hi j _ hj => h i j hi hj⟩⟩

/-! ### Geometry and contact tests -/

private def lookup (v : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) v)

private def column (p : Bits) (k : Fin 3) : Bits :=
  if k = 0 then firstFrame p else if k = 1 then firstFrame (afterFrame p)
  else afterFrame (afterFrame p)

private def point (p : Bits) (i : ℕ) : Site 3 := fun k => lookup (column p k) i

private def same (p : Bits) (i j : ℕ) (k : Fin 3) :=
  decide (lookup (column p k) i = lookup (column p k) j)

private def stepOne (p : Bits) (i j : ℕ) (k : Fin 3) : Bool :=
  let a := lookup (column p k) i
  let b := lookup (column p k) j
  decide (a + 1 = b) || decide (b + 1 = a)

private def nearby (p : Bits) (i j : ℕ) : Bool :=
  (stepOne p i j 0 && same p i j 1 && same p i j 2) ||
  (same p i j 0 && stepOne p i j 1 && same p i j 2) ||
  (same p i j 0 && same p i j 1 && stepOne p i j 2)

private theorem nearby_iff (p : Bits) (i j : ℕ) : nearby p i j = true ↔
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

private def walk (p : Bits) (i j : ℕ) : Bool :=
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

private def path (p : Bits) (s : List ℕ) (i : Fin s.length) := point p i.val

private theorem walk_iff (p : Bits) (s : List ℕ) :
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

private def ends (t : Bits) (r : ℕ) := (lookup (firstFrame t) r, lookup (afterFrame t) r)

private def contact (s p : Bits) (a b : ℕ) : Bool :=
  frameLt (encodeNat a) s && frameLt (encodeNat b) s && decide (a + 1 < b) &&
    decide (lookup s a = lookup s b) && nearby p a b

private def marked (c : Bits) (r q : ℕ) : Bool :=
  let t := afterFrame (afterFrame c)
  let a := ends t r
  let b := ends t q
  contact (firstFrame c) (firstFrame (afterFrame c)) a.1 a.2 &&
    (!(decide (a.1 = b.1) && decide (a.2 = b.2)) || decide (r = q))

private theorem lookup_eq {S : Bits} {s : List ℕ} (hs : bitDecode S = some s)
    {i : ℕ} (hi : i < s.length) : lookup S i = s[i] := by
  have h := frameAt_decode hs (j := encodeNat i) (by rwa [decode_encodeNat])
  unfold lookup
  simpa only [decode_encodeNat] using (Option.some.inj h : decodeNat _ = _)

private theorem contact_iff {S : Bits} {s : List ℕ} (hs : bitDecode S = some s)
    (p : Bits) (a b : ℕ) : contact S p a b = true ↔
      ∃ e : ↥(contacts 3 s (path p s)), (e.val.1.val, e.val.2.val) = (a, b) := by
  classical
  simp only [contact, Bool.and_eq_true, frameLt_decode hs, decode_encodeNat, decide_eq_true_eq,
    nearby_iff]
  constructor
  · rintro ⟨⟨⟨⟨ha, hb⟩, hlt⟩, he⟩, hadj⟩
    rw [lookup_eq hs ha, lookup_eq hs hb] at he
    exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he, hadj⟩⟩, rfl⟩
  · rintro ⟨⟨⟨i, j⟩, h⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, hlt, he, hadj⟩ := Finset.mem_filter.mp h
    rw [lookup_eq hs i.isLt, lookup_eq hs j.isLt]
    exact ⟨⟨⟨⟨i.isLt, j.isLt⟩, hlt⟩, he⟩, hadj⟩

private theorem marked_iff {S : Bits} {s : List ℕ} (hs : bitDecode S = some s)
    (p t : Bits) (K : ℕ) :
    (∀ i j, i < K → j < K → marked (pack S (pack p t)) i j = true) ↔
      ∃ f : Fin K ↪ ↥(contacts 3 s (path p s)),
        ∀ i, ((f i).val.1.val, (f i).val.2.val) = ends t i.val := by
  simp only [marked, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    not_or_iff_imp, decide_eq_true_eq, contact_iff hs, Prod.mk.eta, ← Prod.ext_iff]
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

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let n := firstFrame q.2
  let r := firstFrame (afterFrame q.2)
  let p := firstFrame (afterFrame (afterFrame q.2))
  let t := afterFrame (afterFrame (afterFrame q.2))
  (bitDecode (α := StringFoldingInstance) x).isSome &&
    decide (0 < decodeNat (afterFrame x)) && frameCountEq n (firstFrame x) &&
    (bitDecode (α := List ℕ) r).isSome && sweep walk n p r &&
    sweep marked (afterFrame x) (pack (firstFrame x) (pack p t)) r

private def listed (s : List ℕ) (K : ℕ) (p t : Bits) : Prop :=
  ∃ f : Fin K ↪ ↥(contacts 3 s (path p s)),
    ∀ i, ((f i).val.1.val, (f i).val.2.val) = ends t i.val

private theorem verify_iff {x : Bits} {s : List ℕ} {K : ℕ} (hx : bitDecode x = some (s, K))
    (w : Bits) : verify (x, w) = true ↔
      let n := firstFrame w
      let r := firstFrame (afterFrame w)
      let p := firstFrame (afterFrame (afterFrame w))
      let t := afterFrame (afterFrame (afterFrame w))
      0 < K ∧ s.length = decodeNat n ∧ ∃ l : List ℕ, bitDecode r = some l ∧
        ((∀ i < s.length, i ∈ l) ∧ 0 ∈ l ∧ IsFolding 3 s (path p s)) ∧
        (∀ i < K, i ∈ l) ∧ 0 ∈ l ∧ listed s K p t := by
  unfold listed
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = K := Option.some.inj hk
  simp only [verify, hx, hK, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameCountEq_decode hs, decide_eq_true_eq, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hn
  cases hr : bitDecode (α := List ℕ) (firstFrame (afterFrame w)) with
  | none => simp
  | some l =>
    simp only [Option.isSome_some, true_and, Option.some.injEq, exists_eq_left',
      sweep_iff hr, hK, ← hn, walk_iff, marked_iff hs, and_assoc]

private theorem sound {x w : Bits} {s : List ℕ} {K : ℕ} (hx : bitDecode x = some (s, K))
    (hv : verify (x, w) = true) : WellFormed (s, K) ∧ StringFoldingFeasible 3 (s, K) := by
  obtain ⟨hk, -, _, -, ⟨-, -, hw⟩, -, -, f, -⟩ := (verify_iff hx w).mp hv
  refine ⟨hk, _, hw, ?_⟩
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding f

/-! ### A small witness -/

private def table {m : ℕ} (f : Fin m → ℕ) := bitEncode (List.ofFn f)

private theorem lookup_table {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    lookup (table f) i.val = f i := by
  rw [table, lookup_eq (bitDecode_bitEncode _) (by simp), List.getElem_ofFn]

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

private def positions {n : ℕ} (g : Fin 3 → Fin n → ℕ) :=
  pack (table (g 0)) (pack (table (g 1)) (table (g 2)))

private theorem translate {s : List ℕ} {f : Fin s.length → Site 3} (hf : IsFolding 3 s f)
    {g : Fin 3 → Fin s.length → ℕ}
    (hg : ∀ i j k, (g k i : ℤ) - g k j = f i k - f j k) :
    IsFolding 3 s (path (positions g) s) ∧
      contacts 3 s (path (positions g) s) = contacts 3 s f := by
  have hc (k : Fin 3) : column (positions g) k = table (g k) := by
    fin_cases k <;> simp [column, positions, pack]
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

private def cert {n K : ℕ} (g : Fin 3 → Fin n → ℕ) (a b : Fin K → ℕ) :=
  pack (encodeNat n) (pack (bitEncode (List.range (max n K + 1)))
    (pack (positions g) (pack (table a) (table b))))

private theorem cert_length {n K m : ℕ} {g : Fin 3 → Fin n → ℕ} {a b : Fin K → ℕ}
    (hg : ∀ k i, g k i ≤ 2 * n) (ha : ∀ i, a i < n) (hb : ∀ i, b i < n)
    (hn : n ≤ m) (hK : K ≤ n * n) :
    (cert g a b).length ≤ 20 * ((m + 1) ^ 2 * (2 * (m + 1) ^ 2 + 1) + 1) := by
  let M := (m + 1) ^ 2
  have hm : 2 * n < M := by unfold M; nlinarith
  have hk : K < M := by unfold M; nlinarith [Nat.mul_le_mul hn hn]
  have hl : max n K + 1 ≤ M := by omega
  have ht {d : ℕ} {v : Fin d → ℕ} (hd : d ≤ M) (hv : ∀ i, v i < M) :
      (table v).length ≤ M * (2 * M + 1) := by
    apply bounded_nat_list_encode_length_le _ _ (by simpa using hd)
    simpa using hv
  have hr := bounded_nat_list_encode_length_le (List.range (max n K + 1)) M
    (by simpa using hl) (fun i hi => (List.mem_range.mp hi).trans_le hl)
  have hsize : n.size ≤ M := Nat.size_le.mpr (lt_trans (by omega : n < M) Nat.lt_two_pow_self)
  have hM : M ≤ M * (2 * M + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hg' (k : Fin 3) := ht (v := g k) (by omega) (fun i => (hg k i).trans_lt hm)
  have ha' := ht (v := a) hk.le (fun i => (ha i).trans (by omega))
  have hb' := ht (v := b) hk.le (fun i => (hb i).trans (by omega))
  have h₀ := hg' 0
  have h₁ := hg' 1
  have h₂ := hg' 2
  change (cert g a b).length ≤ 20 * (M * (2 * M + 1) + 1)
  simp only [cert, positions, pack, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  omega

private theorem verify_packed {x : Bits} {s : List ℕ} {K : ℕ} (hx : bitDecode x = some (s, K))
    (hw : WellFormed (s, K)) (p t : Bits) (hwalk : IsFolding 3 s (path p s))
    (e : Fin K ↪ ↥(contacts 3 s (path p s)))
    (he : ∀ i, ((e i).val.1.val, (e i).val.2.val) = ends t i.val) :
    verify (x, pack (encodeNat s.length)
      (pack (bitEncode (List.range (max s.length K + 1))) (pack p t))) = true := by
  rw [verify_iff hx]
  simp only [pack, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  refine ⟨hw, trivial, List.range (max s.length K + 1),
    bitDecode_bitEncode (List.range (max s.length K + 1)),
    ⟨?_, ?_, hwalk⟩, ?_, ?_, ?_⟩
  · intro i hi; rw [List.mem_range]; omega
  · rw [List.mem_range]; omega
  · intro i hi; rw [List.mem_range]; omega
  · rw [List.mem_range]; omega
  · exact ⟨e, he⟩

private theorem complete {x : Bits} {s : List ℕ} {K : ℕ} (hx : bitDecode x = some (s, K))
    (hw : WellFormed (s, K)) (hf : StringFoldingFeasible 3 (s, K)) :
    ∃ w : Bits, w.length ≤ 20 * ((x.length + 1) ^ 2 * (2 * (x.length + 1) ^ 2 + 1) + 1) ∧
      verify (x, w) = true := by
  obtain ⟨f, hfold, hK⟩ := hf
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
  refine ⟨cert g a b, cert_length hbound (fun i => (e i).val.1.isLt)
    (fun i => (e i).val.2.isLt) (decoded_fst_list_length_le hx) hk, ?_⟩
  refine verify_packed hx hw (positions g) (pack (table a) (table b)) hwalk e fun i => ?_
  rw [ends, pack, firstFrame_delimit, afterFrame_delimit, lookup_table, lookup_table]

/-! ### Polynomial time on arbitrary bit strings -/

private def Fast (f : Bits → ℕ) : Prop := IsPolyTime fun s => encodeNat (f s)

private theorem fastDecode {a : Bits → Bits} (ha : IsPolyTime a) :
    Fast fun s => decodeNat (a s) := by
  simpa only [Fast, decode_encodeNat, Nat.add_zero] using polyEncodeAdd ha (polyConst (encodeNat 0))

private theorem Fast.succ {a : Bits → ℕ} (ha : Fast a) : Fast fun s => a s + 1 := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyEncodeAdd ha (polyConst (encodeNat 1))

private theorem Fast.eq {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    IsPolyTime fun s => decide (a s = b s) := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyNatEq ha hb

private theorem Fast.lt {a b : Bits → ℕ} (ha : Fast a) (hb : Fast b) :
    IsPolyTime fun s => decide (a s < b s) := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyNatLt ha hb

private theorem fastLookup {v : Bits → Bits} {i : Bits → ℕ} (hv : IsPolyTime v) (hi : Fast i) :
    Fast fun s => lookup (v s) (i s) := by
  unfold Fast at hi
  exact fastDecode (polyFrameAt hi hv)

private theorem polyNotOr {a b : Bits → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => (!a s || b s) := combine Bool.or (polyNotB ha) hb

private theorem polyOccurs {i : Bits → ℕ} {r : Bits → Bits} (hi : Fast i) (hr : IsPolyTime r) :
    IsPolyTime fun s => occurs (i s) (r s) := by
  unfold Fast at hi
  exact polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hi hr

private theorem polyEvery {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (afterFrame s)))
    {u r : Bits → Bits} (hu : IsPolyTime u) (hr : IsPolyTime r) :
    IsPolyTime fun s => every P (u s) (r s) :=
  polyAllF (P := fun a b => P a (decodeNat b)) hp hu hr

private def FastPairs (P : Bits → ℕ → ℕ → Bool) : Prop :=
  ∀ {c : Bits → Bits} {i j : Bits → ℕ}, IsPolyTime c → Fast i → Fast j →
    IsPolyTime fun s => P (c s) (i s) (j s)

private theorem polySweep {P : Bits → ℕ → ℕ → Bool} (hp : FastPairs P)
    {d c r : Bits → Bits} (hd : IsPolyTime d) (hc : IsPolyTime c) (hr : IsPolyTime r) :
    IsPolyTime fun s => sweep P (d s) (c s) (r s) := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have ht := polyFirstFrame.comp polyAfterFrame
  have hl := ht.comp polyFirstFrame
  have hctx := ht.comp polyAfterFrame
  have hi := fastDecode polyAfterFrame
  have hlt := hi.lt (fastDecode hn)
  have hj : IsPolyTime fun s => inner P (firstFrame s) (decodeNat (afterFrame s)) :=
    polyNotOr hlt (hp hctx (fastDecode hl) hi)
  have hu : IsPolyTime fun s => encodeNat (decodeNat (afterFrame s)) := hi
  have ho : IsPolyTime fun s => outer P (firstFrame s) (decodeNat (afterFrame s)) :=
    combine Bool.and (polyNotOr (hi.succ.lt (fastDecode hn)) (polyOccurs hi.succ hl))
      (polyNotOr hlt (polyEvery (P := inner P) hj (polyPack hn (polyPack hu hctx)) hl))
  exact combine Bool.and (polyOccurs (i := fun _ => 0) (polyConst (encodeNat 0)) hr)
    (polyEvery (P := outer P) ho (polyPack hd (polyPack hr hc)) hr)

private theorem polyColumn {p : Bits → Bits} (hp : IsPolyTime p) (k : Fin 3) :
    IsPolyTime fun s => column (p s) k := by
  unfold column
  by_cases h : k = 0
  · simp only [h, ↓reduceIte]; exact hp.comp polyFirstFrame
  · by_cases h' : k = 1
    · simp only [h', ↓reduceIte]; exact (hp.comp polyAfterFrame).comp polyFirstFrame
    · simp only [h, h', ↓reduceIte]; exact (hp.comp polyAfterFrame).comp polyAfterFrame

private theorem polySame {p : Bits → Bits} {i j : Bits → ℕ} (hp : IsPolyTime p)
    (hi : Fast i) (hj : Fast j) (k : Fin 3) : IsPolyTime fun s => same (p s) (i s) (j s) k :=
  (fastLookup (polyColumn hp k) hi).eq (fastLookup (polyColumn hp k) hj)

private theorem polyNearby : FastPairs nearby := by
  intro p i j hp hi hj
  have e := polySame hp hi hj
  have u (k : Fin 3) : IsPolyTime fun s => stepOne (p s) (i s) (j s) k := by
    have ha := fastLookup (polyColumn hp k) hi
    have hb := fastLookup (polyColumn hp k) hj
    exact combine Bool.or (ha.succ.eq hb) (hb.succ.eq ha)
  exact combine Bool.or (combine Bool.or
    (combine Bool.and (combine Bool.and (u 0) (e 1)) (e 2))
    (combine Bool.and (combine Bool.and (e 0) (u 1)) (e 2)))
    (combine Bool.and (combine Bool.and (e 0) (e 1)) (u 2))

private theorem polyWalk : FastPairs walk := by
  intro p i j hp hi hj
  have e := polySame hp hi hj
  exact combine Bool.and
    (polyNotOr (combine Bool.and (combine Bool.and (e 0) (e 1)) (e 2)) (hi.eq hj))
    (polyNotOr (hj.eq hi.succ) (polyNearby hp hi hj))

private theorem polyContact {S p : Bits → Bits} {a b : Bits → ℕ} (hs : IsPolyTime S)
    (hp : IsPolyTime p) (ha : Fast a) (hb : Fast b) :
    IsPolyTime fun s => contact (S s) (p s) (a s) (b s) := by
  have hua : IsPolyTime fun s => encodeNat (a s) := ha
  have hub : IsPolyTime fun s => encodeNat (b s) := hb
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameLt hua hs) (polyFrameLt hub hs)) (ha.succ.lt hb))
    ((fastLookup hs ha).eq (fastLookup hs hb))) (polyNearby hp ha hb)

private theorem polyMarked : FastPairs marked := by
  intro c i j hc hi hj
  have hr := hc.comp polyAfterFrame
  have ht := hr.comp polyAfterFrame
  have ha := ht.comp polyFirstFrame
  have hb := ht.comp polyAfterFrame
  have hua := fastLookup ha hi
  have hub := fastLookup hb hi
  exact combine Bool.and (polyContact (hc.comp polyFirstFrame) (hr.comp polyFirstFrame) hua hub)
    (polyNotOr (combine Bool.and (hua.eq (fastLookup ha hj)) (hub.eq (fastLookup hb hj)))
      (hi.eq hj))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hw.comp polyFirstFrame
  have hr := (hw.comp polyAfterFrame).comp polyFirstFrame
  have ht := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hp := ht.comp polyFirstFrame
  have hs := hx.comp polyFirstFrame
  have hk := hx.comp polyAfterFrame
  have hlist := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable StringFoldingInstance := polyDecodable_prod hlist polyDecodable_nat
  have hpos : IsPolyTime fun s => decide (0 < decodeNat (afterFrame (unframeBits
      (firstFrame s)))) := Fast.lt (a := fun _ => 0) (polyConst (encodeNat 0)) (fastDecode hk)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) hpos)
    (polyFrameCountEq hn hs)) (hlist _ hr)
  have hwalk := polySweep polyWalk hn hp hr
  have hmarked := polySweep polyMarked hk (polyPack hs (polyPack hp (ht.comp polyAfterFrame))) hr
  refine polyFromRaw (combine Bool.and (combine Bool.and h hwalk) hmarked) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, pack]

/-- **STRING FOLDING (cubic lattice) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem stringFolding_mem_NP :
    stringFoldingDec 3 ∈ Cslib.Complexity.NP := by
  let M : Polynomial ℕ := (Polynomial.X + 1) ^ 2
  refine ⟨Polynomial.C 20 * (M * (Polynomial.C 2 * M + 1) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := StringFoldingInstance) x with
  | none => simp [stringFoldingDec, verify, hx]
  | some v =>
    obtain ⟨s, K⟩ := v
    simp only [stringFoldingDec, hx, decide_eq_true_eq, M, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact ⟨fun ⟨hw, hf⟩ => complete hx hw hf, fun ⟨_, _, hv⟩ => sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.StringFolding
