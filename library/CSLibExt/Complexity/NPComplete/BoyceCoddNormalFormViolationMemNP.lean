/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Databases.ClosureCertificates

/-!
# BOYCE-CODD NORMAL FORM VIOLATION belongs to NP

An instance `(n, F, A')` asks whether the scheme `A'` violates Boyce-Codd normal form for the
dependencies `F` on the attributes `Fin n`
(`CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs`). By
`Cslib.Databases.isBCNF_iff` this holds exactly when some `X ⊆ A'` has an attribute of `A'` outside
its closure `X⁺` and an attribute of `A'` in `X⁺` but not in `X`.

A certificate is a tuple `(X, C, s, t)` of a list `X` of names, a list `C` of pairs `(a, r)` of a
name `a` and a rank `r`, and two names `s` and `t`. Write `Z` for the set of names claimed by
`(X, C)` (`ClosureCertificatesRaw.claimed`): the names in `X` and the first entries of the pairs of
`C`. The check `check` asks that the instance is well formed, that the names of `X`, `s` and `t` are
names of `A'`, that `s ∉ Z`, that `t ∉ X` and `t` is the first entry of a pair of `C`, and that:

* every dependency `(L, R)` of `F` has a name of `L` outside `Z` or every name of `R` in `Z`;
* for every pair `(a, r)` of `C`, some dependency `(L, R)` of `F` has `a ∈ R` and every name of `L`
  in `X` or the first entry of a pair of `C` whose rank is below `r`.

On a well-formed instance the first condition makes the attributes named in `Z` a set that contains
`X` and is closed under `F`, hence contains `X⁺` (`Cslib.Databases.attrClosure_subset_of_closed`),
so `s ∉ X⁺`; the second is a ranked derivation, which gives `a ∈ X⁺` for every pair `(a, r)` of `C`
(`Cslib.Databases.mem_attrClosure_of_ranked`), so `t ∈ X⁺`. These facts about attribute closures
are in `CSLibExt.Databases.ClosureCertificates`; the two conditions are `keepsClaimClosed` and
`rankedStep` of `CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw`, which also checks them on
the raw input.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose scheme
  violates BCNF, and a well-formed instance whose scheme violates BCNF passes the certificate built
  from a violating set `X`, which pairs every attribute of `X⁺ \ X` named on the right side of a
  dependency with its rank from `Cslib.Databases.exists_attrClosure_rank`; that certificate has at
  most `16 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `boyceCoddNormalFormViolation_mem_NP`: BOYCE-CODD NORMAL FORM VIOLATION belongs to NP.

The layout of the proof (a check on decoded instances, its raw form built from the loops of
`FrameLoop`, `checkRaw_eq`, `verify`, `polyVerify` and the certificate bound) is adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Databases MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
open PrimeAttributeName (attrs deps mem_attrs mem_deps)

/-! ### The check on decoded instances -/

/-- The certificate `(X, C, s, t)`: a list `X` of names, a list `C` of pairs `(a, r)` of a name and
a rank, and two names `s` and `t`. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The check of a certificate `(X, C, s, t)` against a decoded instance `(n, F, A')`. -/
private def check : BoyceCoddNormalFormViolationInstance → Certificate → Bool
  | (n, F, S), (X, C, s, t) =>
    (F.all fun p => p.1.all (fun a => decide (a < n)) && p.2.all fun a => decide (a < n)) &&
      S.all (fun a => decide (a < n)) && X.all S.contains && S.contains s && S.contains t &&
      !claimed X C s && !X.contains t && C.any (fun q => decide (q.1 = t)) &&
      C.all (rankedStep F X C) && F.all (keepsClaimClosed X C)

private theorem check_eq_true {n : ℕ} {F : List (List ℕ × List ℕ)} {S X : List ℕ}
    {C : List (ℕ × ℕ)} {s t : ℕ} :
    check (n, F, S) (X, C, s, t) = true ↔
      WellFormed (n, F, S) ∧ (∀ a ∈ X, a ∈ S) ∧ s ∈ S ∧ t ∈ S ∧ claimed X C s = false ∧ t ∉ X ∧
        (∃ q ∈ C, q.1 = t) ∧ (∀ q ∈ C, rankedStep F X C q = true) ∧
        ∀ p ∈ F, keepsClaimClosed X C p = true := by
  have hX : (!X.contains t) = true ↔ t ∉ X := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, Bool.not_eq_true', List.any_eq_true, hX, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance whose scheme violates
BCNF. -/
private theorem check_sound {n : ℕ} {F : List (List ℕ × List ℕ)} {S : List ℕ} {w : Certificate}
    (h : check (n, F, S) w = true) :
    WellFormed (n, F, S) ∧ BoyceCoddNormalFormViolationFeasible (n, F, S) := by
  obtain ⟨X, C, s, t⟩ := w
  obtain ⟨hwf, hXS, hsS, htS, hsZ, htX, ⟨q₀, hq₀, rfl⟩, hder, hcl⟩ := check_eq_true.mp h
  refine ⟨hwf, ?_⟩
  obtain ⟨hFn, hSn⟩ := hwf
  -- the attributes named in `X` or by a pair of `C`
  let Z : Finset (Fin n) := Finset.univ.filter fun a => claimed X C a = true
  have hmemZ : ∀ a : Fin n, a ∈ Z ↔ claimed X C a = true := fun a => by simp [Z]
  have hXZ : attrs n X ⊆ Z := fun a ha =>
    (hmemZ a).mpr (claimed_eq_true.mpr (Or.inl (mem_attrs.mp ha)))
  have hclosed : ∀ g ∈ deps n F, g.lhs ⊆ Z → g.rhs ⊆ Z := by
    intro g hg hl
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    rcases keepsClaimClosed_eq_true.mp (hcl p hp) with ⟨l, hl', hlZ⟩ | hall
    · have hln : l < n := (hFn p hp).1 l hl'
      have := (hmemZ ⟨l, hln⟩).mp (hl (mem_attrs.mpr hl'))
      rw [hlZ] at this
      exact absurd this Bool.false_ne_true
    · intro a ha
      exact (hmemZ a).mpr (hall a (mem_attrs.mp ha))
  have hcloZ := attrClosure_subset_of_closed hXZ hclosed
  -- every pair of `C` names an attribute of the closure, by induction on its rank
  have hC : ∀ (a : Fin n) (k : ℕ), (∃ q ∈ C, q.1 = a ∧ q.2 = k) →
      ∃ g ∈ deps n F, a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ attrs n X ∨
        ∃ k' < k, ∃ q ∈ C, q.1 = b ∧ q.2 = k' := by
    rintro a k ⟨q, hq, hqa, rfl⟩
    obtain ⟨p, hp, hq1, hlhs⟩ := rankedStep_eq_true.mp (hder q hq)
    refine ⟨_, mem_deps.mpr ⟨p, hp, rfl⟩, mem_attrs.mpr (hqa ▸ hq1), fun b hb => ?_⟩
    rcases hlhs b (mem_attrs.mp hb) with hbX | ⟨q', hq', hq'b, hlt⟩
    · exact Or.inl (mem_attrs.mpr hbX)
    · exact Or.inr ⟨q'.2, hlt, q', hq', hq'b, rfl⟩
  obtain ⟨p₀, hp₀, hq₀1, -⟩ := rankedStep_eq_true.mp (hder q₀ hq₀)
  have htn : q₀.1 < n := (hFn p₀ hp₀).2 _ hq₀1
  have htcl : (⟨q₀.1, htn⟩ : Fin n) ∈ attrClosure (deps n F) (attrs n X) :=
    mem_attrClosure_of_ranked hC ⟨q₀, hq₀, rfl, rfl⟩
  have hsn : s < n := hSn s hsS
  have hXS' : attrs n X ⊆ attrs n S := fun a ha => mem_attrs.mpr (hXS _ (mem_attrs.mp ha))
  intro hbcnf
  refine isBCNF_iff.mp hbcnf (attrs n X) (Finset.mem_powerset.mpr hXS') ⟨hXS', ?_, ?_⟩
  · intro hsub
    have h₁ := (hmemZ ⟨s, hsn⟩).mp (hcloZ (hsub (mem_attrs.mpr hsS)))
    rw [hsZ] at h₁
    exact Bool.false_ne_true h₁
  · intro hsub
    exact htX (mem_attrs.mp (hsub (Finset.mem_inter.mpr ⟨htcl, mem_attrs.mpr htS⟩)))

/-- **Completeness.** A well-formed instance `(n, F, A')` whose scheme violates BCNF passes a
certificate `(X, C, s, t)` in which `X` is no longer than the list `A'`, `C` has at most as many
pairs as the right sides of the dependencies of `F` have entries, every name is below `n` and every
rank is at most `n`. -/
private theorem check_complete {n : ℕ} {F : List (List ℕ × List ℕ)} {S : List ℕ}
    (hwf : WellFormed (n, F, S)) (hfeas : BoyceCoddNormalFormViolationFeasible (n, F, S)) :
    ∃ w : Certificate, check (n, F, S) w = true ∧ w.1.length ≤ S.length ∧ (∀ a ∈ w.1, a < n) ∧
      w.2.1.length ≤ (F.map fun p => p.2.length).sum ∧ (∀ q ∈ w.2.1, q.1 < n ∧ q.2 ≤ n) ∧
      w.2.2.1 < n ∧ w.2.2.2 < n := by
  classical
  obtain ⟨hFn, hSn⟩ := hwf
  have hv : ∃ X' ∈ (attrs n S).powerset, IsBCNFViolation (deps n F) (attrs n S) X' := by
    by_contra hno
    exact hfeas (isBCNF_iff.mpr fun X' hX' hv => hno ⟨X', hX', hv⟩)
  obtain ⟨X', -, hXS', hnotS, hnotX⟩ := hv
  obtain ⟨s', hs'S, hs'K⟩ := Finset.not_subset.mp hnotS
  obtain ⟨t', ht'IS, ht'X⟩ := Finset.not_subset.mp hnotX
  obtain ⟨ht'K, ht'S⟩ := Finset.mem_inter.mp ht'IS
  set K := attrClosure (deps n F) X' with hK
  obtain ⟨r, hr_le, hr⟩ := exists_attrClosure_rank (deps n F) X'
  let rk : ℕ → ℕ := fun a => if h : a < n then r ⟨a, h⟩ else 0
  let Xl : List ℕ := S.filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ X')
  let Cl : List (ℕ × ℕ) := ((F.flatMap Prod.snd).filter fun a =>
    decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ K ∧ (⟨a, h⟩ : Fin n) ∉ X')).map fun a => (a, rk a)
  have hXl : ∀ a (h : a < n), a ∈ Xl ↔ (⟨a, h⟩ : Fin n) ∈ X' := by
    intro a h
    simp only [Xl, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h', ha⟩
      exact ha
    · intro ha
      exact ⟨mem_attrs.mp (hXS' ha), h, ha⟩
  have hXl' : ∀ a ∈ Xl, a < n := by
    intro a ha
    simp only [Xl, List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2.1
  have hCl : ∀ q ∈ Cl, ∃ h : q.1 < n,
      (⟨q.1, h⟩ : Fin n) ∈ K ∧ (⟨q.1, h⟩ : Fin n) ∉ X' ∧ q.2 = rk q.1 := by
    intro q hq
    simp only [Cl, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨a, ⟨-, h, haK, haX⟩, rfl⟩ := hq
    exact ⟨h, haK, haX, rfl⟩
  have hCl' : ∀ b : Fin n, b ∈ K → b ∉ X' → ((b : ℕ), r b) ∈ Cl := by
    intro b hbK hbX
    obtain ⟨g, hg, hbg, -⟩ := hr b hbK hbX
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    simp only [Cl, List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    refine ⟨b, ⟨⟨p, hp, mem_attrs.mp hbg⟩, b.isLt, hbK, hbX⟩, ?_⟩
    simp [rk, b.isLt]
  have hZ : ∀ a (h : a < n), claimed Xl Cl a = true ↔ (⟨a, h⟩ : Fin n) ∈ K := by
    intro a h
    rw [claimed_eq_true]
    constructor
    · rintro (ha | ⟨q, hq, rfl⟩)
      · exact subset_attrClosure _ _ ((hXl _ h).mp ha)
      · obtain ⟨h', hqK, -, -⟩ := hCl q hq
        exact hqK
    · intro haK
      by_cases haX : (⟨a, h⟩ : Fin n) ∈ X'
      · exact Or.inl ((hXl a h).mpr haX)
      · exact Or.inr ⟨_, hCl' _ haK haX, rfl⟩
  refine ⟨(Xl, Cl, (s' : ℕ), (t' : ℕ)), check_eq_true.mpr ⟨⟨hFn, hSn⟩, fun a ha =>
    (List.mem_filter.mp ha).1, mem_attrs.mp hs'S, mem_attrs.mp ht'S,
    Bool.eq_false_iff.mpr fun h => hs'K ((hZ _ s'.isLt).mp h),
    fun h => ht'X ((hXl _ t'.isLt).mp h), ⟨_, hCl' t' ht'K ht'X, rfl⟩, ?_, ?_⟩,
    List.length_filter_le _ _, hXl', ?_, ?_, s'.isLt, t'.isLt⟩
  · intro q hq
    obtain ⟨hqn, hqK, hqX, hq2⟩ := hCl q hq
    obtain ⟨g, hg, hqg, hlhs⟩ := hr _ hqK hqX
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    refine rankedStep_eq_true.mpr ⟨p, hp, mem_attrs.mp hqg, fun l hl => ?_⟩
    have hln : l < n := (hFn p hp).1 l hl
    obtain ⟨hbK, hblt⟩ := hlhs ⟨l, hln⟩ (mem_attrs.mpr hl)
    by_cases hbX : (⟨l, hln⟩ : Fin n) ∈ X'
    · exact Or.inl ((hXl l hln).mpr hbX)
    · refine Or.inr ⟨_, hCl' _ hbK hbX, rfl, ?_⟩
      rw [hq2]
      simpa [rk, hqn] using hblt
  · intro p hp
    refine keepsClaimClosed_eq_true.mpr ?_
    by_cases hsub : attrs n p.1 ⊆ K
    · refine Or.inr fun r hr => ?_
      have hrn : r < n := (hFn p hp).2 r hr
      exact (hZ r hrn).mpr (rhs_subset_attrClosure (g := ⟨attrs n p.1, attrs n p.2⟩)
        (mem_deps.mpr ⟨p, hp, rfl⟩) hsub (mem_attrs.mpr hr))
    · obtain ⟨b, hb, hbK⟩ := Finset.not_subset.mp hsub
      exact Or.inl ⟨b, mem_attrs.mp hb, Bool.eq_false_iff.mpr fun h => hbK ((hZ _ b.isLt).mp h)⟩
  · simp only [Cl, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_flatMap])
  · intro q hq
    obtain ⟨h, hqK, -, hq2⟩ := hCl q hq
    refine ⟨h, ?_⟩
    rw [hq2]
    simpa [rk, h] using hr_le ⟨q.1, h⟩

/-! ### The certificate is short -/

/-- A list `T` of pairs of naturals whose entries have at most `m` bits each has an encoding of at
most `|T| (6 m + 3)` bits. -/
private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ m ∧ p.2.size ≤ m) :
    (bitEncode T).length ≤ T.length * (6 * m + 3) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  calc _ ≤ (T.map fun p => (delimit (bitEncode p)).length).length • (6 * m + 3) :=
        List.sum_le_length_nsmul _ _ fun k hk => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
          have := h p hp
          rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
          omega
    _ = T.length * (6 * m + 3) := by simp

/-- **The certificate is short.** Let `x` be a bit string that decodes as `(n, F, A')`. A
certificate `(X, C, s, t)` in which `X` is no longer than the list `A'`, `C` has at most as many
pairs as the right sides of the dependencies of `F` have entries, every name is below `n` and every
rank is at most `n` has an encoding of at most `16 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {n : ℕ} {F : List (List ℕ × List ℕ)}
    {S : List ℕ} (hx : bitDecode x = some (n, F, S)) {w : Certificate}
    (hX : w.1.length ≤ S.length) (hXn : ∀ a ∈ w.1, a < n)
    (hC : w.2.1.length ≤ (F.map fun p => p.2.length).sum)
    (hCn : ∀ q ∈ w.2.1, q.1 < n ∧ q.2 ≤ n) (hs : w.2.2.1 < n) (ht : w.2.2.2 < n) :
    (bitEncode w).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨X, C, s, t⟩ := w
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, Sp, rfl, hFp, hSp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  dsimp only at hX hXn hC hCn hs ht
  -- as in the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← (Option.some.inj hNp : decodeNat Np = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hS : S.length ≤ Sp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hSp
  have hF : (F.map fun p => p.2.length).sum ≤ Fp.length :=
    sum_le_of_decode (fun p => p.2.length)
      (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hb) hFp
  have hXe := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le X n.size
    fun a ha => Nat.size_le_size (hXn a ha).le
  have hCe := length_encode_pairs_le C n.size
    fun q hq => ⟨Nat.size_le_size (hCn q hq).1.le, Nat.size_le_size (hCn q hq).2⟩
  have hse : s.size ≤ n.size := Nat.size_le_size hs.le
  have hte : t.size ≤ n.size := Nat.size_le_size ht.le
  change (delimit (bitEncode X) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode s) ++ bitEncode t))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  set L := 2 * Np.length + 1 + (2 * Fp.length + 1 + Sp.length) with hL
  have hnL : n.size ≤ L := by omega
  have h₁ : X.length * (2 * n.size + 1) ≤ L * (2 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : C.length * (6 * n.size + 3) ≤ L * (6 * L + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith [h₁, h₂, hXe, hCe, hse, hte, hnL]

/-! ### The check on raw bit strings -/

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF fdBelowRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) (firstFrame x)
      (afterFrame (afterFrame x)) &&
    allF natMemRaw (afterFrame (afterFrame x)) (firstFrame w) &&
    natMemRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w))) &&
    natMemRaw (afterFrame (afterFrame x)) (afterFrame (afterFrame (afterFrame w))) &&
    !claimedRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) &&
    !natMemRaw (firstFrame w) (afterFrame (afterFrame (afterFrame w))) &&
    anyF fstEqRaw (afterFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    allF rankedStepRaw (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame w) ++ firstFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    allF keepsClaimClosedRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame x))

/-! ### The raw check reads the decoded instance -/

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : BoyceCoddNormalFormViolationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, F, S⟩ := i
  obtain ⟨X, C, s, t⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hS⟩ := decode_pair_fields hx₁
  obtain ⟨hX, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hs, ht⟩ := decode_pair_fields hw₂
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have es : decodeNat (firstFrame (afterFrame (afterFrame w))) = s := Option.some.inj hs
  have et : decodeNat (afterFrame (afterFrame (afterFrame w))) = t := Option.some.inj ht
  have hlt : allF (fun N a => decide (decodeNat a < decodeNat N)) (firstFrame x)
      (afterFrame (afterFrame x)) = S.all fun a => decide (a < n) := by
    rw [allF_decode hS]
    intro b a hb
    rw [(Option.some.inj hb : decodeNat b = a), en]
  rw [checkRaw, check, allF_decode hF (fun p d hp => fdBelowRaw_eq _ hp), hlt,
    allF_decode hX (fun b a hb => by rw [natMemRaw_eq hS, (Option.some.inj hb : decodeNat b = a)]),
    natMemRaw_eq hS, natMemRaw_eq hS, claimedRaw_eq hX hC, natMemRaw_eq hX, anyF_fstEqRaw_eq _ hC,
    allF_decode hC (fun q e hq => rankedStepRaw_eq hF hX hC hq),
    allF_decode hF (fun p d hp => keepsClaimClosedRaw_eq hX hC hp), en, es, et]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hFr := (hX.comp hA).comp hF
  have hSr := (hX.comp hA).comp hA
  have hXr := hW.comp hF
  have hCr := (hW.comp hA).comp hF
  have hsr := ((hW.comp hA).comp hA).comp hF
  have htr := ((hW.comp hA).comp hA).comp hA
  have hXC := polyPack hXr hCr
  have hLt := polyAllF (P := fun N a => decide (decodeNat a < decodeNat N)) (polyNatLt hA hF) hN hSr
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF (polyFdBelowRaw hF hA) hN hFr) hLt)
      (polyAllF (polyNatMemRaw hF hA) hSr hXr))
      (polyNatMemRaw hSr hsr)) (polyNatMemRaw hSr htr)) (polyNotB (polyClaimedRaw hXC hsr)))
      (polyNotB (polyNatMemRaw hXr htr))) (polyAnyF (polyFstEqRaw hF hA) htr hCr))
      (polyAllF (polyRankedStepRaw hF hA) (polyPack hFr hXC) hCr))
    (polyAllF (polyKeepsClaimClosedRaw hF hA) hXC hFr)

/-! ### Helpers adapted from `ConjunctiveBooleanQueryMemNP`

Both helpers of this section follow the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

/-- **The verifier.** The instance and the certificate decode, and the check passes. Adapted from
`ConjunctiveBooleanQueryMemNP.verify`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BoyceCoddNormalFormViolationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-- The verifier is polynomial-time. Adapted from `ConjunctiveBooleanQueryMemNP.polyVerify`. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BoyceCoddNormalFormViolationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat)))
      (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **BOYCE-CODD NORMAL FORM VIOLATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boyceCoddNormalFormViolation_mem_NP :
    boyceCoddNormalFormViolationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoyceCoddNormalFormViolationInstance) x with
  | none => simp [boyceCoddNormalFormViolationDec, verify, hx]
  | some i =>
    obtain ⟨n, F, S⟩ := i
    simp only [boyceCoddNormalFormViolationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfeas⟩
      obtain ⟨w, hcheck, hX, hXn, hC, hCn, hs, ht⟩ := check_complete hwf hfeas
      refine ⟨bitEncode w, ?_, ?_⟩
      · simpa using length_certificate_le hx hX hXn hC hCn hs ht
      · simpa [verify, hx, checkRaw_eq hx (bitDecode_bitEncode w)] using hcheck
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, checkRaw_eq hx hw, Option.isSome_some, Bool.true_and] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation
