/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryCspDefs
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierSpec
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.DeriveFintype

/-!
# The NP verifier for BINARY CONSTRAINT SATISFACTION

A certificate for an instance with domains $(D_0, \dots, D_{n-1})$ is the canonical encoding of a
list of natural numbers $(a_0, \dots, a_{n-1})$, one value per variable. `cspCheck x w` accepts
iff `x` decodes to an instance, `w` decodes to a list of exactly `n` values, `a_d ∈ D_d` for
every `d < n`, and every constraint `(j, k, P)` has `j < n`, `k < n` and `(a_j, a_k) ∈ P`.
Numbers decode leniently (a payload ending in `0` reads with an implicit leading one), so the
machine normalizes every value it reads before comparing (`normalizeNat`).

* Pure part: `cspCheck_iff` and `binaryCspDec_iff`, which characterizes BINARY CONSTRAINT
  SATISFACTION by `cspCheck` with certificates of length at most `|x| (2 |x| + 1)`.
* Machine view: `cspCheck_eq` reads the check frame by frame, as the machine does: `domCheck`
  (values against domains), `conCheck` and `oneCon` (constraints), `memRaw` and `pairsRaw`
  (membership in raw frame lists), each with laws for the empty list, one frame, and broken
  framing.
* Machine: `prog`, a `TM2` component on 24 stacks over `Bool`. The domain phase reads one
  certificate value per domain, normalizes it, compares it with every domain value, and appends
  it to a value table (`tbl`). The constraint phase walks the table to each constraint's two
  indices with a binary decrement (`decBits`), so a huge index costs one decrement per table
  entry, copies the two values into registers, and scans the relation's pairs. Malformed framing
  anywhere rejects. `run`: it reaches `yes` iff `cspCheck x w`, within
  `1024 (|x| + |w| + 1)³` steps.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.CspVerify

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.Complexity.NPComplete.BinaryCsp Cslib.Complexity.FramedCNF
  Cslib.Complexity.PolynomialEncoding Computability

/-! ### The check as a pure function -/

/-- **The BINARY CONSTRAINT SATISFACTION check.** The check accepts bit strings $x$ and $w$
exactly when $x$ decodes, under the canonical bitstring encoding, to a binary CSP instance with
domain list $(D_0, \dots, D_{n-1})$ and constraint list $C$; $w$ decodes, under the canonical
encoding of lists of natural numbers, to a list $(a_0, \dots, a_{m-1})$ with $m = n$ and
$a_d \in D_d$ for every $d < n$; and every constraint $(j, k, P) \in C$ has $j < n$, $k < n$
and $(a_j, a_k) \in P$. -/
def cspCheck (x w : List Bool) : Bool :=
  match bitDecode (α := BinaryCspInstance) x, bitDecode (α := List ℕ) w with
  | some (ds, cs), some a =>
      decide (a.length = ds.length) && (ds.zip a).all (fun p => decide (p.2 ∈ p.1)) &&
        cs.all fun c => decide (c.1 < a.length) && decide (c.2.1 < a.length) &&
          decide ((a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
  | _, _ => false

private theorem cv_p1_forall2_getD (ds : List (List ℕ))
    (a : List ℕ) :
    List.Forall₂ (fun D v => v ∈ D) ds a ↔
      ds.length = a.length ∧
        ∀ d < ds.length, a.getD d 0 ∈ ds.getD d [] := by
  induction ds generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons v a => simp [List.forall₂_nil_left_iff]
  | cons D ds ih =>
    cases a with
    | nil => simp [List.forall₂_nil_right_iff]
    | cons v a =>
      simp only [List.forall₂_cons]
      constructor
      · rintro ⟨hhead, htail⟩
        obtain ⟨hlen, hbody⟩ := (ih a).mp htail
        refine ⟨by simpa using congrArg Nat.succ hlen, ?_⟩
        intro d hd
        cases d with
        | zero => simpa using hhead
        | succ d =>
          have hd' : d < ds.length := by
            simp at hd
            omega
          have hmem := hbody d hd'
          simpa using hmem
      · rintro ⟨hlen, hbody⟩
        have hlen' : ds.length = a.length := by
          simpa using hlen
        have hhead : v ∈ D := by
          have h0 := hbody 0 (Nat.zero_lt_succ _)
          simpa using h0
        have htail : List.Forall₂ (fun D v => v ∈ D) ds a := by
          apply (ih a).mpr
          refine ⟨hlen', ?_⟩
          intro d hd
          have hd1 : d + 1 < (D :: ds).length := by
            simp
            omega
          have hmem := hbody (d + 1) hd1
          simpa using hmem
        exact ⟨hhead, htail⟩

private theorem cv_p1_zip_iff_getD (ds : List (List ℕ))
    (a : List ℕ) (hlen : a.length = ds.length) :
    (∀ p ∈ ds.zip a, p.2 ∈ p.1) ↔
      ∀ d < ds.length, a.getD d 0 ∈ ds.getD d [] := by
  have hlen' : ds.length = a.length := hlen.symm
  constructor
  · intro hzip
    have hmem : ∀ {D : List ℕ} {v : ℕ},
        (D, v) ∈ ds.zip a → v ∈ D :=
      fun hab => hzip _ hab
    have hfa : List.Forall₂ (fun D v => v ∈ D) ds a :=
      List.forall₂_iff_zip.mpr ⟨hlen', hmem⟩
    exact ((cv_p1_forall2_getD ds a).mp hfa).2
  · intro hdom
    have hfa : List.Forall₂ (fun D v => v ∈ D) ds a :=
      (cv_p1_forall2_getD ds a).mpr ⟨hlen', hdom⟩
    obtain ⟨-, hmem⟩ := List.forall₂_iff_zip.mp hfa
    intro p hp
    obtain ⟨D, v⟩ := p
    exact hmem hp

/-- **Acceptance condition of the check.** For all bit strings $x$ and $w$, the check accepts
$(x, w)$ iff $x$ decodes to a binary CSP instance $i$ with domain list
$(D_0, \dots, D_{n-1})$ and constraint list $C$, $w$ decodes to a list $a$ of natural numbers,
$i$ is well formed, $a$ has length $n$, $a_d \in D_d$ for every $d < n$, and
$(a_j, a_k) \in P$ for every constraint $(j, k, P) \in C$, where $a_i$ reads as $0$ for $i \ge n$.
-/
theorem cspCheck_iff (x w : List Bool) :
    cspCheck x w = true ↔
      ∃ i a, bitDecode (α := BinaryCspInstance) x = some i ∧
        bitDecode (α := List ℕ) w = some a ∧ WellFormed i ∧ a.length = i.1.length ∧
        (∀ d < i.1.length, a.getD d 0 ∈ i.1.getD d []) ∧
        ∀ c ∈ i.2, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2 := by
  unfold cspCheck WellFormed
  cases hx : bitDecode (α := BinaryCspInstance) x with
  | none =>
    simp_all
  | some i =>
    obtain ⟨ds, cs⟩ := i
    cases hw : bitDecode (α := List ℕ) w with
    | none =>
      simp_all
    | some a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      constructor
      · intro hbool
        obtain ⟨⟨hlen, hzip⟩, hcon⟩ := hbool
        have hdom := (cv_p1_zip_iff_getD ds a hlen).mp hzip
        refine ⟨(ds, cs), a, rfl, rfl, ?_, hlen, hdom, ?_⟩
        · intro c hc
          obtain ⟨⟨hb1, hb2⟩, -⟩ := hcon c hc
          rw [hlen] at hb1 hb2
          exact ⟨hb1, hb2⟩
        · intro c hc
          obtain ⟨-, hmem⟩ := hcon c hc
          exact hmem
      · rintro ⟨i, a', heq1, heq2, hwell, hlen, hdom, hmem⟩
        cases heq1
        cases heq2
        have hzip := (cv_p1_zip_iff_getD ds a hlen).mpr hdom
        refine ⟨⟨hlen, hzip⟩, ?_⟩
        intro c hc
        obtain ⟨hb1, hb2⟩ := hwell c hc
        rw [← hlen] at hb1 hb2
        exact ⟨⟨hb1, hb2⟩, hmem c hc⟩

private theorem cv_p1d_frame_le {bs : List (List Bool)} {b : List Bool}
    (hmem : b ∈ bs) :
    (delimit b).length ≤ ((bs.map delimit).flatten).length := by
  induction bs with
  | nil =>
    simp at hmem
  | cons b0 bs ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    cases hmem with
    | inl heq =>
      subst heq
      omega
    | inr hmem' =>
      have hle := ih hmem'
      omega

private theorem cv_p1d_mem_of_flat {bs : List (List Bool)}
    {ds : List (List ℕ)} {D : List ℕ}
    (h : bitDecode ((bs.map delimit).flatten) = some ds)
    (hmem : D ∈ ds) :
    ∃ b, b ∈ bs ∧ bitDecode (α := List ℕ) b = some D := by
  induction bs generalizing ds with
  | nil =>
    simp only [List.map_nil, List.flatten_nil] at h
    have hnil : bitDecode (α := List (List ℕ)) [] = some [] := rfl
    rw [hnil] at h
    have hds : ([] : List (List ℕ)) = ds := Option.some_inj.mp h
    subst hds
    simp at hmem
  | cons b0 bs ih =>
    simp only [List.map_cons, List.flatten_cons] at h
    rw [decode_list_delimit] at h
    cases hb : bitDecode (α := List ℕ) b0 with
    | none =>
      simp [hb] at h
    | some D0 =>
      simp only [hb, Option.bind_some] at h
      cases hr : bitDecode (α := List (List ℕ))
          ((bs.map delimit).flatten) with
      | none =>
        simp [hr] at h
      | some ds' =>
        simp only [hr, Option.map_some] at h
        have hds : D0 :: ds' = ds := Option.some_inj.mp h
        subst hds
        simp only [List.mem_cons] at hmem
        cases hmem with
        | inl heq =>
          subst heq
          refine ⟨b0, ?_, hb⟩
          simp
        | inr hmem' =>
          obtain ⟨b', hb'mem, hb'dec⟩ := ih hr hmem'
          refine ⟨b', ?_, hb'dec⟩
          simp [hb'mem]

/-- **Domain values are no longer than the input.** If a bit string $x$ decodes to a binary CSP
instance and $v$ belongs to one of its domains, then the binary length of $v$ is at most the
length of $x$. -/
theorem size_le_of_mem_domain {x : List Bool} {i : BinaryCspInstance}
    (h : bitDecode (α := BinaryCspInstance) x = some i) {D : List ℕ} (hD : D ∈ i.1) {v : ℕ}
    (hv : v ∈ D) : v.size ≤ x.length := by
  obtain ⟨ds, cs⟩ := i
  obtain ⟨p, r, hx, hp, -⟩ := decoded_pair_parts h
  cases hU : undelimitBlocks p with
  | none =>
    have hdec : (undelimitBlocks p).bind (·.mapM bitDecode) = some ds := hp
    simp [hU] at hdec
  | some bs =>
    have hflat : p = (bs.map delimit).flatten := blocks_decode_sound hU
    subst hflat
    obtain ⟨b, hbmem, hbdec⟩ := cv_p1d_mem_of_flat hp hD
    have hble : (delimit b).length ≤ ((bs.map delimit).flatten).length :=
      cv_p1d_frame_le hbmem
    rw [decode_list_nat] at hbdec
    cases hW : undelimitBlocks b with
    | none =>
      simp [hW] at hbdec
    | some es =>
      simp only [hW, Option.map_some, Option.some_inj] at hbdec
      have hvin : v ∈ es.map decodeNat := by
        rw [hbdec]
        exact hv
      obtain ⟨c, hcmem, hceq⟩ := List.mem_map.mp hvin
      have hflat2 : b = (es.map delimit).flatten := blocks_decode_sound hW
      have hcle : (delimit c).length ≤ b.length := by
        rw [hflat2]
        exact cv_p1d_frame_le hcmem
      have h1 : (decodeNat c).size = (normalizeNat c).length := by
        rw [normalizeNat_eq_encode_decode]
        exact (MetaMathlibExt.BinaryNatEncoding.length_encodeNat _).symm
      have hsz : v.size ≤ c.length + 1 := by
        rw [← hceq, h1]
        exact length_normalizeNat_le c
      simp only [length_delimit] at hble hcle
      have hxlen : x.length =
          (delimit ((bs.map delimit).flatten)).length + r.length := by
        rw [hx, List.length_append]
      simp only [length_delimit] at hxlen
      omega

/-- **BINARY CONSTRAINT SATISFACTION is verified by the check.** A bit string $x$ is in BINARY
CONSTRAINT SATISFACTION iff some bit string $w$ of length at most $|x| (2|x| + 1)$ is accepted
together with $x$ by the check. -/
theorem binaryCspDec_iff (x : List Bool) :
    binaryCspDec x = true ↔
      ∃ w, w.length ≤ x.length * (2 * x.length + 1) ∧ cspCheck x w = true := by
  unfold binaryCspDec
  cases hx : bitDecode (α := BinaryCspInstance) x with
  | none =>
    constructor
    · intro h
      simp at h
    · rintro ⟨w, -, hcheck⟩
      obtain ⟨i, a, heq1, -, -, -, -, -⟩ := (cspCheck_iff x w).mp hcheck
      rw [hx] at heq1
      simp at heq1
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hwell, assign, hlen, hdom, hcon⟩
      have hx' : bitDecode x = some (i.1, i.2) := by
        rw [Prod.mk.eta]
        exact hx
      have hds : i.1.length ≤ x.length := decoded_fst_list_length_le hx'
      have hval : ∀ v ∈ assign, v.size ≤ x.length := by
        intro v hv
        obtain ⟨n, hn, heq⟩ := List.getElem_of_mem hv
        have hn' : n < i.1.length := by
          omega
        have hmem : assign.getD n 0 ∈ i.1.getD n [] := hdom n hn'
        rw [List.getD_eq_getElem _ _ hn, heq] at hmem
        have hDmem : i.1.getD n [] ∈ i.1 := by
          rw [List.getD_eq_getElem _ _ hn']
          exact List.mem_iff_getElem.mpr ⟨n, hn', rfl⟩
        exact size_le_of_mem_domain hx hDmem hmem
      have henc := list_nat_encode_length_le assign x.length hval
      rw [hlen] at henc
      refine ⟨bitEncode assign, henc.trans (Nat.mul_le_mul_right _ hds), ?_⟩
      rw [cspCheck_iff]
      exact ⟨i, assign, hx, bitDecode_bitEncode assign, hwell, hlen, hdom, hcon⟩
    · rintro ⟨w, -, hcheck⟩
      obtain ⟨j, a, heq1, -, hwell, hlen, hdom, hmem⟩ :=
        (cspCheck_iff x w).mp hcheck
      have hsm : some i = some j := by
        rw [← hx, heq1]
      have hji : i = j := by
        simpa using hsm
      subst hji
      exact ⟨hwell, a, hlen, hdom, hmem⟩

/-! ### The machine's view of the check -/

/-- **Membership of a value in a raw value list.** For $v \in \mathbb{N}$ and a bit string $q$,
the result is `none` if $q$ does not decode to a list of natural numbers $D$, and otherwise
whether $v \in D$. -/
def memRaw (v : ℕ) (q : List Bool) : Option Bool :=
  (bitDecode (α := List ℕ) q).map fun D => decide (v ∈ D)

/-- **Certificate against the domains.** For bit strings $p$ and $w$, the result is $a$ when $p$
decodes to a list of domains $(D_0, \dots, D_{n-1})$, $w$ decodes to a list $a$ of exactly $n$
natural numbers and $a_d \in D_d$ for every $d < n$; otherwise it is `none`. -/
def domCheck (p w : List Bool) : Option (List ℕ) :=
  match bitDecode (α := List (List ℕ)) p, bitDecode (α := List ℕ) w with
  | some ds, some a =>
      if a.length = ds.length ∧ ∀ q ∈ ds.zip a, q.2 ∈ q.1 then some a else none
  | _, _ => none

/-- **Membership of a pair in a raw relation.** For $u, v \in \mathbb{N}$ and a bit string $r$,
the result is `none` if $r$ does not decode to a list $P$ of pairs of natural numbers, and
otherwise whether $(u, v) \in P$. -/
def pairsRaw (u v : ℕ) (r : List Bool) : Option Bool :=
  (bitDecode (α := List (ℕ × ℕ)) r).map fun P => decide ((u, v) ∈ P)

/-- **One constraint against the values.** For a list $a$ of natural numbers and a bit string
$q$, the result is true iff $q$ decodes to a constraint $(j, k, P)$ with $j$ and $k$ less than
the length of $a$ and $(a_j, a_k) \in P$. -/
def oneCon (a : List ℕ) (q : List Bool) : Bool :=
  match bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) q with
  | some c => decide (c.1 < a.length) && decide (c.2.1 < a.length) &&
      decide ((a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
  | none => false

/-- **All constraints against the values.** For a list $a$ of natural numbers and a bit string
$r$, the result is true iff $r$ decodes to a list of constraints and every constraint
$(j, k, P)$ in it has $j$ and $k$ less than the length of $a$ and $(a_j, a_k) \in P$. -/
def conCheck (a : List ℕ) (r : List Bool) : Bool :=
  match bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) r with
  | some cs => cs.all fun c => decide (c.1 < a.length) && decide (c.2.1 < a.length) &&
      decide ((a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
  | none => false

/-- **Membership in the empty raw list.** No value belongs to the list that the empty bit
string decodes to. -/
theorem memRaw_nil (v : ℕ) : memRaw v [] = some false := by
  have hnil : bitDecode (α := List ℕ) ([] : List Bool) = some [] := rfl
  simp [memRaw, hnil]

private theorem cv_p2_mem_cons (v d : ℕ) (D : List ℕ) :
    decide (v ∈ d :: D) = (decide (d = v) || decide (v ∈ D)) := by
  simp only [List.mem_cons]
  cases Decidable.em (v = d) with
  | inl h =>
    subst h
    simp
  | inr h =>
    have h1 : ¬(d = v) := fun hh => h hh.symm
    simp [h, h1]

/-- **Membership after one frame.** For a frame with payload $e$ followed by a bit string $r$,
the membership of $v$ is the membership of $v$ in $r$, or'ed with whether $e$ decodes to $v$. -/
theorem memRaw_delimit (v : ℕ) (e r : List Bool) :
    memRaw v (delimit e ++ r) = (memRaw v r).map (decide (decodeNat e = v) || ·) := by
  have hnat : ∀ p : List Bool, bitDecode (α := ℕ) p = some (decodeNat p) :=
    fun p => rfl
  unfold memRaw
  rw [decode_list_delimit, hnat e]
  simp only [Option.bind_some]
  cases hr' : bitDecode (α := List ℕ) r with
  | none => simp
  | some D =>
    simp only [Option.map_some]
    rw [cv_p2_mem_cons]

/-- **Membership in a broken raw list.** A nonempty bit string that does not start with a frame
does not decode to a list of values. -/
theorem memRaw_of_undelimit_none {v : ℕ} {r : List Bool} (hr : r ≠ [])
    (h : undelimit r = none) : memRaw v r = none := by
  unfold memRaw
  rw [decode_list_none_of_undelimit_none hr h]
  rfl

/-- **Pair membership in the empty raw relation.** No pair belongs to the relation that the
empty bit string decodes to. -/
theorem pairsRaw_nil (u v : ℕ) : pairsRaw u v [] = some false := by
  have hnil : bitDecode (α := List (ℕ × ℕ)) ([] : List Bool) = some [] := rfl
  simp [pairsRaw, hnil]

private theorem cv_p2_pair_mem (u v dp dq : ℕ) (P : List (ℕ × ℕ)) :
    decide ((u, v) ∈ (dp, dq) :: P) =
      (decide (dp = u ∧ dq = v) || decide ((u, v) ∈ P)) := by
  simp only [List.mem_cons]
  cases Decidable.em ((u, v) = (dp, dq)) with
  | inl h =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨huv, hvv⟩ := h
    subst huv
    subst hvv
    simp
  | inr h =>
    have h2 : ¬(u = dp ∧ v = dq) := by simpa [Prod.mk.injEq] using h
    have h1 : ¬(dp = u ∧ dq = v) := fun hc => h2 ⟨hc.1.symm, hc.2.symm⟩
    simp [h, h1]

/-- **Pair membership after one frame.** For a frame with payload $q$ followed by a bit string
$r$: if $q$ starts with a frame $p_0$ followed by $q_0$, the membership of $(u, v)$ is its
membership in $r$, or'ed with whether $p_0$ decodes to $u$ and $q_0$ to $v$; otherwise the
result is `none`. -/
theorem pairsRaw_delimit (u v : ℕ) (q r : List Bool) :
    pairsRaw u v (delimit q ++ r) =
      match undelimit q with
      | some (p₀, q₀) =>
          (pairsRaw u v r).map (decide (decodeNat p₀ = u ∧ decodeNat q₀ = v) || ·)
      | none => none := by
  have hnat : ∀ p : List Bool, bitDecode (α := ℕ) p = some (decodeNat p) :=
    fun p => rfl
  have hpair : ∀ s : List Bool, bitDecode (α := ℕ × ℕ) s =
      match undelimit s with
      | none => none
      | some (block, rest) =>
        match bitDecode (α := ℕ) block, bitDecode (α := ℕ) rest with
        | some a, some b => some (a, b)
        | _, _ => none := fun s => rfl
  unfold pairsRaw
  rw [decode_list_delimit]
  cases hq : undelimit q with
  | none => simp [hpair q, hq]
  | some pq =>
    obtain ⟨p₀, q₀⟩ := pq
    simp only [hpair q, hq, hnat p₀, hnat q₀, Option.bind_some]
    cases hr' : bitDecode (α := List (ℕ × ℕ)) r with
    | none => simp
    | some P =>
      simp only [Option.map_some]
      rw [cv_p2_pair_mem]

/-- **Pair membership in a broken raw relation.** A nonempty bit string that does not start with
a frame does not decode to a relation. -/
theorem pairsRaw_of_undelimit_none {u v : ℕ} {r : List Bool} (hr : r ≠ [])
    (h : undelimit r = none) : pairsRaw u v r = none := by
  unfold pairsRaw
  rw [decode_list_none_of_undelimit_none hr h]
  rfl

/-- **No domains left.** Against the empty domain list, a certificate passes iff it is empty. -/
theorem domCheck_nil (w : List Bool) : domCheck [] w = if w = [] then some [] else none := by
  have h1 : bitDecode (α := List (List ℕ)) [] = some [] := rfl
  cases w with
  | nil =>
    have h2 : bitDecode (α := List ℕ) [] = some [] := rfl
    simp [domCheck, h1, h2]
  | cons b w' =>
    cases hB : bitDecode (α := List ℕ) (b :: w') with
    | none =>
      simp [domCheck, h1, hB]
    | some a =>
      cases a with
      | nil =>
        have h2 := decode_list_nat (b :: w')
        rw [hB] at h2
        cases hU : undelimitBlocks (b :: w') with
        | none =>
          simp_all
        | some bs =>
          rw [hU] at h2
          simp only [Option.map_some, Option.some_inj] at h2
          cases bs with
          | nil =>
            have hsnd := blocks_decode_sound hU
            simp at hsnd
          | cons b0 bs' =>
            simp at h2
      | cons c cs =>
        simp [domCheck, h1, hB]

private theorem cv_p3_decode_nat (p : List Bool) :
    bitDecode (α := ℕ) p = some (decodeNat p) := by
  have hnil : bitDecode (α := List ℕ) [] = some [] := rfl
  have hblocks : undelimitBlocks ([] : List Bool) = some [] := rfl
  have h1 := decode_list_delimit (α := ℕ) p []
  rw [hnil] at h1
  have hU : undelimitBlocks (delimit p ++ []) = some [p] := by
    simp only [blocks_delimit, hblocks, Option.map_some]
  have h2 : bitDecode (α := List ℕ) (delimit p ++ []) = some [decodeNat p] := by
    simp only [decode_list_nat, hU, Option.map_some, List.map_cons, List.map_nil]
  rw [h2] at h1
  cases hbp : bitDecode (α := ℕ) p with
  | none =>
    simp_all
  | some n =>
    simp_all

/-- **One domain, then the rest.** For a domain frame with payload $q$ followed by $p$: the
certificate must start with a frame $e$ whose value $v$ belongs to the list $q$ decodes to, and
then the rest of the certificate must pass against $p$; the values are $v$ followed by the rest.
-/
theorem domCheck_delimit (q p w : List Bool) :
    domCheck (delimit q ++ p) w =
      match undelimit w with
      | some (e, w') =>
          match memRaw (decodeNat e) q with
          | some true => (domCheck p w').map (decodeNat e :: ·)
          | _ => none
      | none => none := by
  cases hW : undelimit w with
  | none =>
    cases w with
    | nil =>
      clear hW
      have h2 : bitDecode (α := List ℕ) [] = some [] := rfl
      have hD := decode_list_delimit (α := List ℕ) q p
      cases hBq : bitDecode (α := List ℕ) q with
      | none =>
        have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = none := by
          simp [hD, hBq]
        simp [domCheck, hDs, h2]
      | some D =>
        cases hBp : bitDecode (α := List (List ℕ)) p with
        | none =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = none := by
            simp [hD, hBq, hBp]
          simp [domCheck, hDs, h2]
        | some ds =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = some (D :: ds) := by
            simp [hD, hBq, hBp]
          simp [domCheck, hDs, h2]
    | cons b w' =>
      have hBw := decode_list_none_of_undelimit_none (α := ℕ) (x := b :: w') (by simp) hW
      simp [domCheck, hBw]
  | some val =>
    obtain ⟨e, w'⟩ := val
    have hweq : w = delimit e ++ w' := (Cslib.CookLevin.undelimit_eq_some_iff w e w').mp hW
    rw [hweq]
    have hD := decode_list_delimit (α := List ℕ) q p
    have hA := decode_list_delimit (α := ℕ) e w'
    have hnat := cv_p3_decode_nat e
    cases hBq : bitDecode (α := List ℕ) q with
    | none =>
      have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = none := by
        simp [hD, hBq]
      have hmem : memRaw (decodeNat e) q = none := by
        simp [memRaw, hBq]
      simp [domCheck, hDs, hmem]
    | some D =>
      have hmem : memRaw (decodeNat e) q = some (decide (decodeNat e ∈ D)) := by
        simp [memRaw, hBq]
      cases hdec : decide (decodeNat e ∈ D) with
      | true =>
        have hmemT : decodeNat e ∈ D := of_decide_eq_true hdec
        cases hBp : bitDecode (α := List (List ℕ)) p with
        | none =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = none := by
            simp [hD, hBq, hBp]
          simp [domCheck, hDs, hBp, hmem, hdec]
        | some ds =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = some (D :: ds) := by
            simp [hD, hBq, hBp]
          cases hBw' : bitDecode (α := List ℕ) w' with
          | none =>
            have hAw : bitDecode (α := List ℕ) (delimit e ++ w') = none := by
              simp [hA, hnat, hBw']
            simp [domCheck, hDs, hAw, hBp, hBw', hmem, hdec]
          | some as =>
            have hAw : bitDecode (α := List ℕ) (delimit e ++ w') =
                some (decodeNat e :: as) := by
              simp [hA, hnat, hBw']
            have hcond : ((decodeNat e :: as).length = (D :: ds).length ∧
                ∀ x ∈ (D :: ds).zip (decodeNat e :: as), x.2 ∈ x.1) ↔
                (as.length = ds.length ∧ ∀ x ∈ ds.zip as, x.2 ∈ x.1) := by
              rw [List.zip_cons_cons]
              constructor
              · intro h
                have hlen : as.length = ds.length := by
                  have h1 : as.length + 1 = ds.length + 1 := by simpa using h.1
                  omega
                exact ⟨hlen, fun x hx => h.2 x (List.mem_cons.mpr (Or.inr hx))⟩
              · intro h
                refine ⟨?_, ?_⟩
                · simp [List.length_cons, h.1]
                · intro x hx
                  cases List.mem_cons.mp hx with
                  | inl heq => rw [heq]; exact hmemT
                  | inr hmem => exact h.2 x hmem
            simp only [domCheck, hDs, hAw, hBp, hBw', hcond, hmem, hdec]
            by_cases hC : as.length = ds.length ∧ ∀ x ∈ ds.zip as, x.2 ∈ x.1
            · simp [hC]
            · simp
      | false =>
        have hmemF : decodeNat e ∉ D := of_decide_eq_false hdec
        cases hBp : bitDecode (α := List (List ℕ)) p with
        | none =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = none := by
            simp [hD, hBq, hBp]
          simp [domCheck, hDs, hmem, hdec]
        | some ds =>
          have hDs : bitDecode (α := List (List ℕ)) (delimit q ++ p) = some (D :: ds) := by
            simp [hD, hBq, hBp]
          cases hBw' : bitDecode (α := List ℕ) w' with
          | none =>
            have hAw : bitDecode (α := List ℕ) (delimit e ++ w') = none := by
              simp [hA, hnat, hBw']
            simp [domCheck, hDs, hAw, hmem, hdec]
          | some as =>
            have hAw : bitDecode (α := List ℕ) (delimit e ++ w') =
                some (decodeNat e :: as) := by
              simp [hA, hnat, hBw']
            have hcondF : ¬((decodeNat e :: as).length = (D :: ds).length ∧
                ∀ x ∈ (D :: ds).zip (decodeNat e :: as), x.2 ∈ x.1) := by
              intro hcon
              rw [List.zip_cons_cons] at hcon
              have hmem0 := hcon.2 (D, decodeNat e) (List.mem_cons.mpr (Or.inl rfl))
              exact hmemF hmem0
            simp only [domCheck, hDs, hAw, hcondF, hmem, hdec, ite_false]

/-- **Broken domain list.** A nonempty domain list that does not start with a frame fails. -/
theorem domCheck_of_undelimit_none {p w : List Bool} (hp : p ≠ []) (h : undelimit p = none) :
    domCheck p w = none := by
  have hdec := decode_list_none_of_undelimit_none (α := List ℕ) hp h
  simp [domCheck, hdec]

private theorem cv_p3_pair_decode {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (x : List Bool) : bitDecode (α := β × γ) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
          match (bitDecode (α := β) block), (bitDecode (α := γ) rest) with
          | some b, some c => some (b, c)
          | _, _ => none := by
  rfl

/-- **One constraint, read frame by frame.** A constraint written as a frame $j$, a frame $k$
and a rest $r$ passes iff $j$ and $k$ decode to indices less than the length of $a$ and the pair
of their values belongs to the relation $r$ decodes to. -/
theorem oneCon_delimit (a : List ℕ) (j k r : List Bool) :
    oneCon a (delimit j ++ (delimit k ++ r)) =
      (decide (decodeNat j < a.length) && decide (decodeNat k < a.length) &&
        pairsRaw (a.getD (decodeNat j) 0) (a.getD (decodeNat k) 0) r == some true) := by
  have hnat_j := cv_p3_decode_nat j
  have hnat_k := cv_p3_decode_nat k
  have hu1 : undelimit (delimit j ++ (delimit k ++ r)) = some (j, delimit k ++ r) :=
    undelimit_delimit j (delimit k ++ r)
  have hu2 : undelimit (delimit k ++ r) = some (k, r) := undelimit_delimit k r
  have hp1 := cv_p3_pair_decode (β := ℕ) (γ := ℕ × List (ℕ × ℕ)) (delimit j ++ (delimit k ++ r))
  have hp2 := cv_p3_pair_decode (β := ℕ) (γ := List (ℕ × ℕ)) (delimit k ++ r)
  have hbeq1 : ((none : Option Bool) == some true) = false := rfl
  have hbeq2 : ((some true : Option Bool) == some true) = true := rfl
  have hbeq3 : ((some false : Option Bool) == some true) = false := rfl
  cases hPr : bitDecode (α := List (ℕ × ℕ)) r with
  | none =>
    have hC : bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) (delimit j ++ (delimit k ++ r)) = none := by
      simp [hp1, hu1, hnat_j, hp2, hu2, hnat_k, hPr]
    have hpraw : pairsRaw (a.getD (decodeNat j) 0) (a.getD (decodeNat k) 0) r = none := by
      simp only [pairsRaw, hPr, Option.map_none]
    simp only [oneCon, hC, hpraw, hbeq1, Bool.and_false]
  | some P =>
    have hC : bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) (delimit j ++ (delimit k ++ r)) =
        some (decodeNat j, decodeNat k, P) := by
      simp [hp1, hu1, hnat_j, hp2, hu2, hnat_k, hPr]
    cases hmem : decide ((a.getD (decodeNat j) 0, a.getD (decodeNat k) 0) ∈ P) with
    | true =>
      have hpraw : pairsRaw (a.getD (decodeNat j) 0) (a.getD (decodeNat k) 0) r =
          some true := by
        simp only [pairsRaw, hPr, hmem, Option.map_some]
      simp only [oneCon, hC, hpraw, hmem, hbeq2]
    | false =>
      have hpraw : pairsRaw (a.getD (decodeNat j) 0) (a.getD (decodeNat k) 0) r =
          some false := by
        simp only [pairsRaw, hPr, hmem, Option.map_some]
      simp only [oneCon, hC, hpraw, hmem, hbeq3, Bool.and_false]

/-- **Broken constraint.** A constraint without a first frame, or without a second frame after
its first, fails. -/
theorem oneCon_eq_false {a : List ℕ} {q : List Bool}
    (h : undelimit q = none ∨ ∃ j r, undelimit q = some (j, r) ∧ undelimit r = none) :
    oneCon a q = false := by
  have hp := cv_p3_pair_decode (β := ℕ) (γ := ℕ × List (ℕ × ℕ)) q
  cases h with
  | inl hnone =>
    have hC : bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) q = none := by
      simp [hp, hnone]
    simp [oneCon, hC]
  | inr hex =>
    obtain ⟨j, r, hjr, hnone⟩ := hex
    have hp2 := cv_p3_pair_decode (β := ℕ) (γ := List (ℕ × ℕ)) r
    have hC : bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) q = none := by
      simp [hp, hjr, hp2, hnone]
    simp [oneCon, hC]

/-- **No constraints left.** The empty constraint list passes. -/
theorem conCheck_nil (a : List ℕ) : conCheck a [] = true := by
  have hC : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) [] = some [] := rfl
  simp [conCheck, hC]

/-- **One constraint, then the rest.** A constraint frame followed by $r$ passes iff the
constraint passes and $r$ passes. -/
theorem conCheck_delimit (a : List ℕ) (q r : List Bool) :
    conCheck a (delimit q ++ r) = (oneCon a q && conCheck a r) := by
  have hD := decode_list_delimit (α := ℕ × ℕ × List (ℕ × ℕ)) q r
  cases hBq : bitDecode (α := ℕ × ℕ × List (ℕ × ℕ)) q with
  | none =>
    have hC : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) (delimit q ++ r) = none := by
      simp [hD, hBq]
    simp [conCheck, hC, oneCon, hBq]
  | some c =>
    cases hBr : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) r with
    | none =>
      have hC : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) (delimit q ++ r) = none := by
        simp [hD, hBq, hBr]
      simp [conCheck, hC, oneCon, hBq, hBr]
    | some cs =>
      have hC : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) (delimit q ++ r) =
          some (c :: cs) := by
        simp [hD, hBq, hBr]
      simp [conCheck, hC, oneCon, hBq, hBr]

/-- **Broken constraint list.** A nonempty constraint list that does not start with a frame
fails. -/
theorem conCheck_of_undelimit_none {a : List ℕ} {r : List Bool} (hr : r ≠ [])
    (h : undelimit r = none) : conCheck a r = false := by
  have hC := decode_list_none_of_undelimit_none (α := ℕ × ℕ × List (ℕ × ℕ)) hr h
  simp [conCheck, hC]

/-- **The check in machine order.** The check reads the domain frame $p$ of $x$, checks the
certificate against it, and then checks the remaining constraint list $r$ of $x$ against the
certificate's values. -/
theorem cspCheck_eq (x w : List Bool) :
    cspCheck x w =
      match undelimit x with
      | none => false
      | some (p, r) =>
          match domCheck p w with
          | none => false
          | some a => conCheck a r := by
  cases hx : undelimit x with
  | none =>
    have hdec : bitDecode (α := BinaryCspInstance) x = none := by
      have hp := cv_p3_pair_decode (β := List (List ℕ))
        (γ := List (ℕ × ℕ × List (ℕ × ℕ))) x
      simp [hp, hx]
    cases hw : bitDecode (α := List ℕ) w with
    | none => simp [cspCheck, hdec, hw]
    | some a => simp [cspCheck, hdec, hw]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hp := cv_p3_pair_decode (β := List (List ℕ))
      (γ := List (ℕ × ℕ × List (ℕ × ℕ))) x
    cases hdp : bitDecode (α := List (List ℕ)) p with
    | none =>
      have hdec : bitDecode (α := BinaryCspInstance) x = none := by
        simp [hp, hx, hdp]
      cases hw : bitDecode (α := List ℕ) w with
      | none =>
        have hdom : domCheck p w = none := by simp [domCheck, hdp, hw]
        simp [cspCheck, hdec, hdom]
      | some a =>
        have hdom : domCheck p w = none := by simp [domCheck, hdp, hw]
        simp [cspCheck, hdec, hdom]
    | some ds =>
      cases hdr : bitDecode (α := List (ℕ × ℕ × List (ℕ × ℕ))) r with
      | none =>
        have hdec : bitDecode (α := BinaryCspInstance) x = none := by
          simp [hp, hx, hdp, hdr]
        have hcon : ∀ b, conCheck b r = false := fun b => by simp [conCheck, hdr]
        cases hw : bitDecode (α := List ℕ) w with
        | none =>
          have hdom : domCheck p w = none := by simp [domCheck, hdp, hw]
          simp [cspCheck, hdec, hdom]
        | some a =>
          cases hdm : domCheck p w with
          | none => simp [cspCheck, hdec, hw, hdm]
          | some b => simp [cspCheck, hdec, hw, hdm, hcon]
      | some cs =>
        have hdec : bitDecode (α := BinaryCspInstance) x = some (ds, cs) := by
          simp [hp, hx, hdp, hdr]
        cases hw : bitDecode (α := List ℕ) w with
        | none =>
          have hdom : domCheck p w = none := by simp [domCheck, hdp, hw]
          simp [cspCheck, hdec, hw, hdom]
        | some a =>
          have hall : (ds.zip a).all (fun p => decide (p.2 ∈ p.1)) =
              decide (∀ q ∈ ds.zip a, q.2 ∈ q.1) := by
            by_cases hmem : ∀ q ∈ ds.zip a, q.2 ∈ q.1
            · have e1 : decide (∀ q ∈ ds.zip a, q.2 ∈ q.1) = true :=
                decide_eq_true hmem
              have e2 : (ds.zip a).all (fun p => decide (p.2 ∈ p.1)) = true := by
                rw [List.all_eq_true]
                intro q hq
                exact decide_eq_true (hmem q hq)
              rw [e1, e2]
            · have e1 : decide (∀ q ∈ ds.zip a, q.2 ∈ q.1) = false :=
                decide_eq_false hmem
              have e2 : (ds.zip a).all (fun p => decide (p.2 ∈ p.1)) = false := by
                cases hall : (ds.zip a).all (fun p => decide (p.2 ∈ p.1)) with
                | true =>
                  exfalso
                  exact hmem fun q hq =>
                    of_decide_eq_true ((List.all_eq_true.mp hall) q hq)
                | false => rfl
              rw [e1, e2]
          by_cases hcond : a.length = ds.length ∧ ∀ q ∈ ds.zip a, q.2 ∈ q.1
          · have e1 : decide (a.length = ds.length) = true :=
              decide_eq_true hcond.1
            have e2 : decide (∀ q ∈ ds.zip a, q.2 ∈ q.1) = true :=
              decide_eq_true hcond.2
            have hif : (if a.length = ds.length ∧ ∀ q ∈ ds.zip a, q.2 ∈ q.1 then
                some a else none) = some a := ite_eq_left hcond
            simp [cspCheck, hdec, hw, domCheck, hdp, hif, conCheck, hdr,
              hall, e1, e2]
          · by_cases hlen : a.length = ds.length
            · have hnm : ¬ ∀ q ∈ ds.zip a, q.2 ∈ q.1 :=
                fun h => hcond ⟨hlen, h⟩
              have hcondF : ¬(a.length = ds.length ∧
                  ∀ q ∈ ds.zip a, q.2 ∈ q.1) := fun h => hnm h.2
              have hif : (if a.length = ds.length ∧ ∀ q ∈ ds.zip a, q.2 ∈ q.1 then
                  some a else none) = none := ite_eq_right hcondF
              have e2 : decide (∀ q ∈ ds.zip a, q.2 ∈ q.1) = false :=
                decide_eq_false hnm
              simp [cspCheck, hdec, hw, domCheck, hdp, hif, hall, e2]
            · have hcondF : ¬(a.length = ds.length ∧
                  ∀ q ∈ ds.zip a, q.2 ∈ q.1) := fun h => hlen h.1
              have hif : (if a.length = ds.length ∧ ∀ q ∈ ds.zip a, q.2 ∈ q.1 then
                  some a else none) = none := ite_eq_right hcondF
              have e1 : decide (a.length = ds.length) = false :=
                decide_eq_false hlen
              simp [cspCheck, hdec, hw, domCheck, hdp, hif, e1]

/-! ### Registers, the value table and the binary decrement -/

/-- Register contents: binary representation, most significant bit on top. -/
def rc (v : ℕ) : List Bool := (encodeNat v).reverse

/-- The value table: the frames of the register contents, in order. -/
def tbl (as : List ℕ) : List Bool := as.flatMap fun v => delimit (rc v)

/-- **Binary predecessor**, least significant bit first. -/
def decBits : List Bool → List Bool
  | [] => []
  | false :: u => true :: decBits u
  | true :: u => if u = [] then [] else false :: u

/-- **The binary predecessor.** The predecessor of the binary encoding of $n + 1$ is the binary
encoding of $n$. -/
theorem decBits_encodeNat (n : ℕ) : decBits (encodeNat (n + 1)) = encodeNat n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcons := MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := n + 1)
      (by omega)
    by_cases hodd : (n + 1) % 2 = 1
    · have hhead : decide ((n + 1) % 2 = 1) = true := decide_eq_true hodd
      rw [hcons, hhead]
      by_cases hempty : encodeNat ((n + 1) / 2) = []
      · have hdiv0 : (n + 1) / 2 = 0 := by
          have h : encodeNat ((n + 1) / 2) = encodeNat 0 := hempty.trans rfl
          exact Cslib.Complexity.SatVerifier.encodeNat_inj.mp h
        have hn0 : n = 0 := by omega
        rw [hempty, hn0]
        have e0 : encodeNat 0 = [] := rfl
        rw [e0]
        simp [decBits]
      · have hdec : decBits (true :: encodeNat ((n + 1) / 2)) =
            false :: encodeNat ((n + 1) / 2) := by
          simp [decBits, hempty]
        rw [hdec]
        have hn : n ≠ 0 := by
          intro hz
          subst hz
          have h10 : (0 + 1) / 2 = 0 := by omega
          rw [h10] at hempty
          exact hempty rfl
        have hmod : n % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hconsn := MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := n) hn
        have hne : n % 2 ≠ 1 := by omega
        have hheadn : decide (n % 2 = 1) = false := decide_eq_false hne
        rw [hconsn, hheadn, hdiv]
    · have hhead : decide ((n + 1) % 2 = 1) = false := decide_eq_false hodd
      rw [hcons, hhead]
      have hdec : decBits (false :: encodeNat ((n + 1) / 2)) =
          true :: decBits (encodeNat ((n + 1) / 2)) := by
        simp [decBits]
      rw [hdec]
      have hnodd : n % 2 = 1 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      have hn : n ≠ 0 := by omega
      have hconsn := MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := n) hn
      have hheadn : decide (n % 2 = 1) = true := decide_eq_true hnodd
      rw [hconsn, hheadn, hdiv]
      have hlt : n / 2 < n := by omega
      rw [ih (n / 2) hlt]

section PolyDecBits

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.ComplexityTheory

-- The predecessor `decBits` is a finite-state scan that holds back one bit.
private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep (l : List Bool) :
    StreamScan.scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : List Bool) : StreamScan.scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [StreamScan.scan, decStep, ih]
  have h₁ (l : List Bool) :
      StreamScan.scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l => simp [StreamScan.scan, decStep, h₂]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [StreamScan.scan, decStep, decBits, ih, h₁]

/-- **The binary predecessor is polynomial-time.** On bit strings read least significant bit
first, the map taking the binary encoding of $n + 1$ to that of $n$ is computable in polynomial
time, by a finite-state scan that holds back one bit. -/
theorem polyDecBits : IsPolyTime decBits := by
  have h := StreamScan.polyScan decStep (fun _ => []) 0
  rwa [show StreamScan.scan decStep (fun _ => []) 0 = decBits from funext scan_decStep] at h

end PolyDecBits

/-- **Normalizing a reversed payload.** Reversing the normalization of a payload gives the
register contents of the value it decodes to. -/
theorem reverse_normalizeNat (r : List Bool) : (normalizeNat r).reverse = rc (decodeNat r) := by
  rw [normalizeNat_eq_encode_decode]
  rfl

private theorem cv_rc_decodeNat_length_le (e : List Bool) :
    (rc (decodeNat e)).length ≤ e.length + 1 := by
  have h := reverse_normalizeNat e
  have hle := length_normalizeNat_le e
  rw [← h, List.length_reverse]
  exact hle

private theorem cv_p1b_delimit_rc_le (b : List Bool) :
    (delimit (rc (decodeNat b))).length + 1 ≤
      4 * (delimit b).length := by
  have hrc := cv_rc_decodeNat_length_le b
  simp only [length_delimit]
  omega

private theorem cv_p1b_tbl_flat (bs : List (List Bool)) :
    (tbl (bs.map decodeNat)).length + (bs.map decodeNat).length ≤
      4 * ((bs.map delimit).flatten).length := by
  induction bs with
  | nil =>
    simp [tbl]
  | cons b bs ih =>
    have hper := cv_p1b_delimit_rc_le b
    unfold tbl at ih ⊢
    simp only [List.map_cons, List.flatMap_cons,
      List.flatten_cons, List.length_append,
      List.length_cons] at ih ⊢
    omega

/-- **Size of the value table.** If $w$ decodes to a list $a$ of natural numbers, the value
table of $a$ together with one cell per value takes at most $4|w|$ bits. -/
theorem tbl_length_le {w : List Bool} {a : List ℕ} (h : bitDecode (α := List ℕ) w = some a) :
    (tbl a).length + a.length ≤ 4 * w.length := by
  rw [decode_list_nat] at h
  cases hw : undelimitBlocks w with
  | none =>
    simp [hw] at h
  | some bs =>
    simp only [hw, Option.map_some] at h
    have ha : bs.map decodeNat = a := by cases h; rfl
    have hAux : undelimitBlocksAux w.length w = some bs := hw
    have hflat := blocks_decode_sound hAux
    rw [← ha, hflat]
    exact cv_p1b_tbl_flat bs

/-! ### The machine -/

/-- **Stacks of the verifier.** Input $X$, certificate $W$, and work stacks: frame buffers,
domain and value registers, the value table $A$ with its scratch $T$, index registers, the two
value registers $U$ and $V$, pair buffers, comparison scratch, and a sink. -/
inductive K
  | X | W | Rv | Dp | E | R | Y | S1 | S2 | Z | A | T | C | Jr | J | D | S3 | S4 | U | V | Pf
  | Fr | Qr | Junk
  deriving DecidableEq

/-- `K` is finite. -/
instance K.instFintypeEnumFix : Fintype K where
  elems := ⟨↑[K.X, .W, .Rv, .Dp, .E, .R, .Y, .S1, .S2, .Z, .A, .T, .C, .Jr, .J, .D, .S3,
    .S4, .U, .V, .Pf, .Fr, .Qr, .Junk], by decide⟩
  complete := fun x => by cases x <;> decide

/-- **Value register for an index.** The value at the first index is loaded into $U$, and the
value at the second into $V$. -/
def reg : Bool → K
  | false => .U
  | true => .V

/-- **Labels of the verifier.** Labels for the domain phase, the constraint phase (index reading,
decrement, table walk, copy), the pair loop, cleanup, and the two halting labels. -/
inductive Lab
  | split | splitMv | dom | domRd | domMv | certRd | certNrm
  | el (f : Bool) | elRd (f : Bool) | elNrm (f : Bool) | elCmp (f : Bool) | elRs (f e : Bool)
  | elClS (f : Bool) | elClY (f : Bool) | domEmit | certEnd | tblMv
  | con | conRd | conMv | ixRd (e : Bool) | ixNrm (e : Bool) | ixMv (e : Bool) | lk (e : Bool)
  | dec₁ (e : Bool) | dec₂ (e : Bool) | dec₃ (e : Bool) | skRd (e : Bool) | skMv (e : Bool)
  | skEmit (e : Bool) | cpRd (e : Bool) | cpSplit (e : Bool) | cpEmit (e : Bool)
  | tblRs (e : Bool)
  | pr (f : Bool) | prRd (f : Bool) | prMv (f : Bool) | fstRd (f : Bool) | fstNrm (f : Bool)
  | sndMv (f : Bool) | sndNrm (f : Bool) | cmpU (f : Bool) | rsU (f e : Bool)
  | clSU (f e : Bool) | cmpV (f e : Bool) | rsV (f e e' : Bool) | clSV (f g : Bool)
  | clFst (f : Bool) | clSnd (f : Bool) | clU | clV | yes | no
  deriving DecidableEq, Fintype

/-- **Statements of the verifier**: `TM2` statements over `Bool` on every stack, with the
verifier's labels and a one-bit internal state. -/
abbrev Stmt := TM2.Stmt (fun _ : K => Bool) Lab Bool

/-- **Normalize a reversed payload in place.** If the top of $k$ is $0$, push a $1$; then go to
`next`. -/
def nrmS (k : K) (next : Lab) : Stmt :=
  .peek k (fun _ o => decide (o = some false)) <|
    .branch id (.push k (fun _ => true) (.goto fun _ => next)) (.goto fun _ => next)

/-- **Branch on an empty stack.** Go to $\ell_0$ if $k$ is empty and to $\ell_1$ otherwise. -/
def ifEmpty (k : K) (l₀ l₁ : Lab) : Stmt :=
  .peek k (fun _ o => o.isNone) <| .branch id (.goto fun _ => l₀) (.goto fun _ => l₁)

/-- **The BINARY CONSTRAINT SATISFACTION verifier machine.** -/
def prog : Lab → Stmt
  | .split => Block.read .X .Rv some id .split .splitMv .no
  | .splitMv => moveB .Rv .Dp some id .splitMv .dom
  | .dom => ifEmpty .Dp .certEnd .domRd
  | .domRd => Block.read .Dp .Rv some id .domRd .domMv .no
  | .domMv => moveB .Rv .E some id .domMv .certRd
  | .certRd => Block.read .W .R some id .certRd .certNrm .no
  | .certNrm => nrmS .R (.el false)
  | .el f => ifEmpty .E (if f then .domEmit else .no) (.elRd f)
  | .elRd f => Block.read .E .Y some id (.elRd f) (.elNrm f) .no
  | .elNrm f => nrmS .Y (.elCmp f)
  | .elCmp f => cmpB .R .Y .S1 .S2 some some id id (.elCmp f) (.elRs f true) (.elRs f false)
  | .elRs f e => moveB .S1 .R some id (.elRs f e) (.elClS (f || e))
  | .elClS f => moveB .S2 .Junk some id (.elClS f) (.elClY f)
  | .elClY f => moveB .Y .Junk some id (.elClY f) (.el f)
  | .domEmit => emitFrame .R .Z some id .domEmit .dom
  | .certEnd => ifEmpty .W .tblMv .no
  | .tblMv => moveB .Z .A some id .tblMv .con
  | .con => ifEmpty .X .yes .conRd
  | .conRd => Block.read .X .Rv some id .conRd .conMv .no
  | .conMv => moveB .Rv .C some id .conMv (.ixRd false)
  | .ixRd e => Block.read .C .Jr some id (.ixRd e) (.ixNrm e) .no
  | .ixNrm e => nrmS .Jr (.ixMv e)
  | .ixMv e => moveB .Jr .J some id (.ixMv e) (.lk e)
  | .lk e => ifEmpty .J (.cpRd e) (.dec₁ e)
  | .dec₁ e => .pop .J (fun _ o => o.getD true) <|
      .branch id (.goto fun _ => .dec₂ e) (.push .D (fun _ => true) (.goto fun _ => .dec₁ e))
  | .dec₂ e => .peek .J (fun _ o => o.isSome) <|
      .branch id (.push .J (fun _ => false) (.goto fun _ => .dec₃ e)) (.goto fun _ => .dec₃ e)
  | .dec₃ e => moveB .D .J some id (.dec₃ e) (.skRd e)
  | .skRd e => Block.read .A .S3 some id (.skRd e) (.skMv e) .no
  | .skMv e => moveB .S3 .S4 some id (.skMv e) (.skEmit e)
  | .skEmit e => emitFrame .S4 .T some id (.skEmit e) (.lk e)
  | .cpRd e => Block.read .A .S3 some id (.cpRd e) (.cpSplit e) .no
  | .cpSplit e => splitB .S3 (reg e) .S4 some id id (.cpSplit e) (.cpEmit e)
  | .cpEmit e => emitFrame .S4 .T some id (.cpEmit e) (.tblRs e)
  | .tblRs e => moveB .T .A some id (.tblRs e) (if e then .pr false else .ixRd true)
  | .pr f => ifEmpty .C (if f then .clU else .no) (.prRd f)
  | .prRd f => Block.read .C .Rv some id (.prRd f) (.prMv f) .no
  | .prMv f => moveB .Rv .Pf some id (.prMv f) (.fstRd f)
  | .fstRd f => Block.read .Pf .Fr some id (.fstRd f) (.fstNrm f) .no
  | .fstNrm f => nrmS .Fr (.sndMv f)
  | .sndMv f => moveB .Pf .Qr some id (.sndMv f) (.sndNrm f)
  | .sndNrm f => nrmS .Qr (.cmpU f)
  | .cmpU f => cmpB .U .Fr .S1 .S2 some some id id (.cmpU f) (.rsU f true) (.rsU f false)
  | .rsU f e => moveB .S1 .U some id (.rsU f e) (.clSU f e)
  | .clSU f e => moveB .S2 .Junk some id (.clSU f e) (.cmpV f e)
  | .cmpV f e =>
      cmpB .V .Qr .S1 .S2 some some id id (.cmpV f e) (.rsV f e true) (.rsV f e false)
  | .rsV f e e' => moveB .S1 .V some id (.rsV f e e') (.clSV f (e && e'))
  | .clSV f g => moveB .S2 .Junk some id (.clSV f g) (.clFst (f || g))
  | .clFst f => moveB .Fr .Junk some id (.clFst f) (.clSnd f)
  | .clSnd f => moveB .Qr .Junk some id (.clSnd f) (.pr f)
  | .clU => moveB .U .Junk some id .clU .clV
  | .clV => moveB .V .Junk some id .clV .con
  | .yes | .no => .halt

/-- **Start label of the verifier**: read the domain frame of the input. -/
def start : Lab := .split

/-! ### Kernel sites -/

/-- **Reading one frame.** At a label running `Block.read a b`, with $a$ holding a frame with
payload $p$ followed by $r$ and $b$ empty, the machine reaches the good label in exactly
$|p| + 1$ steps, with $a$ holding $r$, $b$ holding $p$ reversed, and every other stack kept. -/
theorem read_frame {l good bad : Lab} {a b : K}
    (hp : prog l = Block.read a b some id l good bad) (hab : a ≠ b) (p r : List Bool)
    (v : Bool) (St : ∀ _ : K, List Bool) (ha : St a = delimit p ++ r) (hb : St b = []) :
    ∃ v' S', Run prog (p.length + 1) ⟨some l, v, St⟩ ⟨some good, v', S'⟩ ∧ S' a = r ∧
      S' b = p.reverse ∧ ∀ k, k ≠ a → k ≠ b → S' k = St k := by
  have hS : St a = (delimit p).map id ++ r := by simp [ha]
  obtain ⟨S', hrun, ha', hb', hrest⟩ :=
    Block.run_delimit hp hab id (fun _ => rfl) p r v St hS
  refine ⟨false, S', hrun, ha', ?_, hrest⟩
  simpa [hb] using hb'

/-- **Reading a broken frame.** At a label running `Block.read a b`, if $a$ does not start with
a frame, the machine reaches the bad label within $|a| + 1$ steps. -/
theorem read_bad {l good bad : Lab} {a b : K}
    (hp : prog l = Block.read a b some id l good bad) (hab : a ≠ b) (v : Bool)
    (St : ∀ _ : K, List Bool) (h : undelimit (St a) = none) :
    ∃ v' S', RunLe prog ((St a).length + 1) ⟨some l, v, St⟩ ⟨some bad, v', S'⟩ := by
  have hS : St a = (St a).map id := by simp
  exact Block.run_none hp hab id (fun _ => rfl) (St a) v St hS h

/-- **Moving a whole stack.** At a label running `moveB a b`, the machine moves all of $a$ onto
$b$, reversed, in exactly $|a| + 1$ steps, keeping every other stack. -/
theorem move_run {l next : Lab} {a b : K} (hp : prog l = moveB a b some id l next)
    (hab : a ≠ b) (v : Bool) (St : ∀ _ : K, List Bool) :
    ∃ v' S', Run prog ((St a).length + 1) ⟨some l, v, St⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
      S' b = (St a).reverse ++ St b ∧ ∀ k, k ≠ a → k ≠ b → S' k = St k := by
  have hS : St a = St a ++ [] := by simp
  have hbb : IsBitBlock (some : Bool → Option Bool) (St a) (St a) := rfl
  have he : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) := rfl
  obtain ⟨v', S', hrun, ha', hb', hrest⟩ :=
    moveB_run hp hab (St a) (St a) [] v St hS hbb he
  refine ⟨v', S', hrun, ha', ?_, hrest⟩
  simpa using hb'

/-- **Emitting a frame.** At a label running `emitFrame a b`, the machine pushes the frame of
all of $a$ onto $b$, reversed, in exactly $|a| + 1$ steps, emptying $a$ and keeping every other
stack. -/
theorem emit_run {l next : Lab} {a b : K} (hp : prog l = emitFrame a b some id l next)
    (hab : a ≠ b) (v : Bool) (St : ∀ _ : K, List Bool) :
    ∃ v' S', Run prog ((St a).length + 1) ⟨some l, v, St⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
      S' b = (delimit (St a)).reverse ++ St b ∧ ∀ k, k ≠ a → k ≠ b → S' k = St k := by
  have he : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) := rfl
  have hS : St a = (St a).map id ++ [] := by simp
  obtain ⟨S', hrun, ha', hb', hrest⟩ :=
    emitFrame_run hp hab id (fun _ => rfl) (St a) [] v St he hS
  refine ⟨false, S', hrun, ha', ?_, hrest⟩
  simpa using hb'

/-- **Normalizing a reversed payload.** At a label running `nrmS k`, with $k$ holding a payload
$p$ reversed, the machine leaves the register contents of the value of $p$ on $k$ in one step,
keeping every other stack. -/
theorem nrm_run {l next : Lab} {k : K} (hp : prog l = nrmS k next) (p : List Bool) (v : Bool)
    (St : ∀ _ : K, List Bool) (hk : St k = p.reverse) :
    ∃ v' S', Run prog 1 ⟨some l, v, St⟩ ⟨some next, v', S'⟩ ∧ S' k = rc (decodeNat p) ∧
      ∀ q, q ≠ k → S' q = St q := by
  have hhead : (St k).head? = p.getLast? := by rw [hk, List.head?_reverse]
  by_cases h : (St k).head? = some false
  · have hgl : p.getLast? = some false := by rw [← hhead]; exact h
    have hnorm : normalizeNat p = p ++ [true] := by
      unfold normalizeNat
      simp [hgl]
    refine ⟨true, Function.update St k (true :: St k), Run.single ?_, ?_, ?_⟩
    · rw [hp]
      unfold nrmS
      simp [h]
    · calc (Function.update St k (true :: St k)) k
          = true :: St k := Function.update_self _ _ _
        _ = true :: p.reverse := by rw [hk]
        _ = (p ++ [true]).reverse := by simp [List.reverse_append]
        _ = (normalizeNat p).reverse := by rw [hnorm]
        _ = rc (decodeNat p) := reverse_normalizeNat p
    · intro q hq
      exact Function.update_of_ne hq _ _
  · have hgl : p.getLast? ≠ some false := by
      intro hc
      apply h
      rw [hhead]
      exact hc
    have hnorm : normalizeNat p = p := by
      unfold normalizeNat
      simp [hgl]
    refine ⟨false, St, Run.single ?_, ?_, fun q _ => rfl⟩
    · rw [hp]
      unfold nrmS
      simp [h]
    · calc St k = p.reverse := hk
        _ = (normalizeNat p).reverse := by rw [hnorm]
        _ = rc (decodeNat p) := reverse_normalizeNat p

/-- **Testing for an empty stack.** At a label running `ifEmpty k`, the machine goes in one step
to $\ell_0$ if $k$ is empty and to $\ell_1$ otherwise, keeping every stack. -/
theorem empty_run {l l₀ l₁ : Lab} {k : K} (hp : prog l = ifEmpty k l₀ l₁) (v : Bool)
    (St : ∀ _ : K, List Bool) :
    ∃ v', Run prog 1 ⟨some l, v, St⟩ ⟨some (if St k = [] then l₀ else l₁), v', St⟩ := by
  refine ⟨(St k).head?.isNone, Run.single ?_⟩
  rw [hp]
  unfold ifEmpty
  cases hSk : St k with
  | nil => simp [hSk]
  | cons b t => simp [hSk]

private theorem cv_k2_rc_eq {u e : ℕ} : rc u = rc e ↔ u = e := by
  constructor
  · intro h
    unfold rc at h
    have h2 := congrArg List.reverse h
    rw [List.reverse_reverse, List.reverse_reverse] at h2
    exact Cslib.Complexity.SatVerifier.encodeNat_inj.mp h2
  · intro h
    rw [h]

private theorem cv_k2_prefix_len {c l : List Bool} (h : c <+: l) :
    c.length ≤ l.length := by
  obtain ⟨t, ht⟩ := h
  have hlen := congrArg List.length ht
  simp [List.length_append] at hlen ⊢
  omega

/-- **Comparing a certificate value with a domain value.** From `elCmp f` with $R$ holding the
register contents of $u$, $Y$ those of $e$ and both comparison scratch stacks empty, the machine
reaches `el (f || decide (u = e))` within $3|rc(e)| + 4$ steps, with $R$ restored, $Y$ and the
scratch stacks empty, and every other stack except the sink kept. -/
theorem cmpEl_run (f : Bool) (u e : ℕ) (v : Bool) (St : ∀ _ : K, List Bool)
    (hR : St .R = rc u) (hY : St .Y = rc e) (h1 : St .S1 = []) (h2 : St .S2 = []) :
    ∃ v' S', RunLe prog (3 * (rc e).length + 4) ⟨some (.elCmp f), v, St⟩
      ⟨some (.el (f || decide (u = e))), v', S'⟩ ∧ S' .R = rc u ∧ S' .Y = [] ∧
      S' .S1 = [] ∧ S' .S2 = [] ∧
      ∀ k, k ≠ .R → k ≠ .Y → k ≠ .S1 → k ≠ .S2 → k ≠ .Junk → S' k = St k := by
  have hD : Distinct4 K.R K.Y K.S1 K.S2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hcmp : prog (.elCmp f) =
      cmpB .R .Y .S1 .S2 some some id id (.elCmp f) (.elRs f true)
        (.elRs f false) := rfl
  have hRapp : St .R = rc u ++ [] := by rw [hR, List.append_nil]
  have hYapp : St .Y = rc e ++ [] := by rw [hY, List.append_nil]
  have hRbb : IsBitBlock (some : Bool → Option Bool) (rc u) (rc u) := rfl
  have hYbb : IsBitBlock (some : Bool → Option Bool) (rc e) (rc e) := rfl
  have hRend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  have hYend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  obtain ⟨c, v1, S1, hcU, hcE, _, hrun1, hS1R, hS1Y, hS1S1, hS1S2,
    hfr1⟩ :=
    cmpB_run hcmp hD (rc u) (rc e) (rc u) [] (rc e) [] v St hRapp
      hYapp hRbb hYbb hRend hYend
  have eS1Y : S1 .Y = (rc e).drop c.length := by
    rw [hS1Y, List.append_nil]
  have eS1S2 : S1 .S2 = c.reverse := by
    rw [hS1S2, h2, List.map_id, List.append_nil]
  have hlab : (if rc u = rc e then Lab.elRs f true else Lab.elRs f false) =
      Lab.elRs f (decide (u = e)) := by
    by_cases h : u = e
    · subst h
      simp
    · have hrc : rc u ≠ rc e := fun hrc => h (cv_k2_rc_eq.mp hrc)
      simp [hrc, h]
  rw [hlab] at hrun1
  have hrsHp : prog (.elRs f (decide (u = e))) =
      moveB .S1 .R some id (.elRs f (decide (u = e)))
        (.elClS (f || decide (u = e))) := rfl
  have hta : (.S1 : K) ≠ .R := by decide
  have hdt : ∀ bit, (some : Bool → Option Bool) (id bit) = some bit :=
    fun bit => rfl
  have hga : ∀ x bit, (some : Bool → Option Bool) x = some bit →
      id bit = x := fun x bit hx => (Option.some_inj.mp hx).symm
  have hSt1 : S1 .S1 = (c.map id).reverse ++ ([] : List Bool) := by
    rw [hS1S1, h1]
  obtain ⟨v2, S2, hrun2, hS2S1, hS2R, hfr2⟩ :=
    moveB_restore hrsHp hta hdt hga (rc u) c (rc u) [] [] v1 S1 hRbb
      hcU hSt1 hS1R hRend
  have eS2R : S2 .R = rc u := by rw [hS2R, List.append_nil]
  have eS2Y : S2 .Y = (rc e).drop c.length :=
    Eq.trans (hfr2 .Y (by decide) (by decide)) eS1Y
  have eS2S2 : S2 .S2 = c.reverse :=
    Eq.trans (hfr2 .S2 (by decide) (by decide)) eS1S2
  have hclsHp : prog (.elClS (f || decide (u = e))) =
      moveB .S2 .Junk some id (.elClS (f || decide (u = e)))
        (.elClY (f || decide (u = e))) := rfl
  have hclsNe : (.S2 : K) ≠ .Junk := by decide
  obtain ⟨v3, S3, hrun3, hS3S2, _, hfr3⟩ :=
    move_run hclsHp hclsNe v2 S2
  have hlenS2 : (S2 .S2).length = c.length := by
    rw [eS2S2, List.length_reverse]
  rw [hlenS2] at hrun3
  have eS3R : S3 .R = rc u :=
    Eq.trans (hfr3 .R (by decide) (by decide)) eS2R
  have eS3S1 : S3 .S1 = [] :=
    Eq.trans (hfr3 .S1 (by decide) (by decide)) hS2S1
  have eS3Y : S3 .Y = (rc e).drop c.length :=
    Eq.trans (hfr3 .Y (by decide) (by decide)) eS2Y
  have hclyHp : prog (.elClY (f || decide (u = e))) =
      moveB .Y .Junk some id (.elClY (f || decide (u = e)))
        (.el (f || decide (u = e))) := rfl
  have hclyNe : (.Y : K) ≠ .Junk := by decide
  obtain ⟨v4, S4, hrun4, hS4Y, _, hfr4⟩ :=
    move_run hclyHp hclyNe v3 S3
  have hlenY : (S3 .Y).length = (rc e).length - c.length := by
    rw [eS3Y, List.length_drop]
  rw [hlenY] at hrun4
  have hrun12 := Run.trans hrun1 hrun2
  have hrun123 := Run.trans hrun12 hrun3
  have hrun1234 := Run.trans hrun123 hrun4
  have hcLe : c.length ≤ (rc e).length := cv_k2_prefix_len hcE
  have hle : RunLe prog (3 * (rc e).length + 4) ⟨some (.elCmp f), v, St⟩
      ⟨some (.el (f || decide (u = e))), v4, S4⟩ :=
    Run.le hrun1234 (by omega)
  have eS4R : S4 .R = rc u :=
    Eq.trans (hfr4 .R (by decide) (by decide)) eS3R
  have eS4S1 : S4 .S1 = [] :=
    Eq.trans (hfr4 .S1 (by decide) (by decide)) eS3S1
  have eS4S2 : S4 .S2 = [] :=
    Eq.trans (hfr4 .S2 (by decide) (by decide)) hS3S2
  have hframe : ∀ k, k ≠ .R → k ≠ .Y → k ≠ .S1 → k ≠ .S2 →
      k ≠ .Junk → S4 k = St k := by
    intro k hRk hYk hS1k hS2k hJk
    calc S4 k = S3 k := hfr4 k hYk hJk
      _ = S2 k := hfr3 k hS2k hJk
      _ = S1 k := hfr2 k hS1k hRk
      _ = St k := hfr1 k hRk hYk hS1k hS2k
  exact ⟨v4, S4, hle, eS4R, hS4Y, eS4S1, eS4S2, hframe⟩

/-- **Comparing a pair with the two value registers.** From `cmpU f` with $U$, $V$, $F_r$, $Q_r$
holding the register contents of $u$, $w$, $p$, $q$ and the comparison scratch stacks empty, the
machine reaches `pr (f || decide (p = u ∧ q = w))` within $3|rc(p)| + 3|rc(q)| + 8$ steps, with
$U$ and $V$ kept, $F_r$, $Q_r$ and the scratch stacks empty, and every other stack except the
sink kept. -/
theorem cmpPair_run (f : Bool) (u w p q : ℕ) (v : Bool) (St : ∀ _ : K, List Bool)
    (hU : St .U = rc u) (hV : St .V = rc w) (hF : St .Fr = rc p) (hQ : St .Qr = rc q)
    (h1 : St .S1 = []) (h2 : St .S2 = []) :
    ∃ v' S', RunLe prog (3 * (rc p).length + 3 * (rc q).length + 8) ⟨some (.cmpU f), v, St⟩
      ⟨some (.pr (f || decide (p = u ∧ q = w))), v', S'⟩ ∧ S' .U = rc u ∧ S' .V = rc w ∧
      S' .Fr = [] ∧ S' .Qr = [] ∧ S' .S1 = [] ∧ S' .S2 = [] ∧
      ∀ k, k ≠ .U → k ≠ .V → k ≠ .Fr → k ≠ .Qr → k ≠ .S1 → k ≠ .S2 → k ≠ .Junk →
        S' k = St k := by
  have hD : Distinct4 K.U K.Fr K.S1 K.S2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hcmp : prog (.cmpU f) =
      cmpB .U .Fr .S1 .S2 some some id id (.cmpU f) (.rsU f true)
        (.rsU f false) := rfl
  have hUapp : St .U = rc u ++ [] := by rw [hU, List.append_nil]
  have hFapp : St .Fr = rc p ++ [] := by rw [hF, List.append_nil]
  have hUbb : IsBitBlock (some : Bool → Option Bool) (rc u) (rc u) := rfl
  have hFbb : IsBitBlock (some : Bool → Option Bool) (rc p) (rc p) := rfl
  have hUend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  have hFend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  obtain ⟨c1, v1, S1, hcU1, hcF1, _, hrun1, hS1U, hS1F, hS1S1, hS1S2,
    hfr1⟩ :=
    cmpB_run hcmp hD (rc u) (rc p) (rc u) [] (rc p) [] v St hUapp
      hFapp hUbb hFbb hUend hFend
  have eS1F : S1 .Fr = (rc p).drop c1.length := by
    rw [hS1F, List.append_nil]
  have eS1S2 : S1 .S2 = c1.reverse := by
    rw [hS1S2, h2, List.map_id, List.append_nil]
  have hlab1 : (if rc u = rc p then Lab.rsU f true else Lab.rsU f false) =
      Lab.rsU f (decide (p = u)) := by
    by_cases h : p = u
    · subst h
      simp
    · have hrc : rc u ≠ rc p := fun hrc => h (cv_k2_rc_eq.mp hrc).symm
      simp [hrc, h]
  rw [hlab1] at hrun1
  have hrsHp : prog (.rsU f (decide (p = u))) =
      moveB .S1 .U some id (.rsU f (decide (p = u)))
        (.clSU f (decide (p = u))) := rfl
  have hta : (.S1 : K) ≠ .U := by decide
  have hdt : ∀ bit, (some : Bool → Option Bool) (id bit) = some bit :=
    fun bit => rfl
  have hga : ∀ x bit, (some : Bool → Option Bool) x = some bit →
      id bit = x := fun x bit hx => (Option.some_inj.mp hx).symm
  have hSt1 : S1 .S1 = (c1.map id).reverse ++ ([] : List Bool) := by
    rw [hS1S1, h1]
  obtain ⟨v2, S2, hrun2, hS2S1, hS2U, hfr2⟩ :=
    moveB_restore hrsHp hta hdt hga (rc u) c1 (rc u) [] [] v1 S1 hUbb
      hcU1 hSt1 hS1U hUend
  have eS2U : S2 .U = rc u := by rw [hS2U, List.append_nil]
  have eS2F : S2 .Fr = (rc p).drop c1.length :=
    Eq.trans (hfr2 .Fr (by decide) (by decide)) eS1F
  have eS2S2 : S2 .S2 = c1.reverse :=
    Eq.trans (hfr2 .S2 (by decide) (by decide)) eS1S2
  have eS1V : S1 .V = rc w :=
    Eq.trans (hfr1 .V (by decide) (by decide) (by decide) (by decide)) hV
  have eS2V : S2 .V = rc w :=
    Eq.trans (hfr2 .V (by decide) (by decide)) eS1V
  have eS1Q : S1 .Qr = rc q :=
    Eq.trans (hfr1 .Qr (by decide) (by decide) (by decide) (by decide)) hQ
  have eS2Q : S2 .Qr = rc q :=
    Eq.trans (hfr2 .Qr (by decide) (by decide)) eS1Q
  have hclsHp : prog (.clSU f (decide (p = u))) =
      moveB .S2 .Junk some id (.clSU f (decide (p = u)))
        (.cmpV f (decide (p = u))) := rfl
  have hclsNe : (.S2 : K) ≠ .Junk := by decide
  obtain ⟨v3, S3, hrun3, hS3S2, _, hfr3⟩ :=
    move_run hclsHp hclsNe v2 S2
  have hlenS2 : (S2 .S2).length = c1.length := by
    rw [eS2S2, List.length_reverse]
  rw [hlenS2] at hrun3
  have eS3U : S3 .U = rc u :=
    Eq.trans (hfr3 .U (by decide) (by decide)) eS2U
  have eS3S1 : S3 .S1 = [] :=
    Eq.trans (hfr3 .S1 (by decide) (by decide)) hS2S1
  have eS3F : S3 .Fr = (rc p).drop c1.length :=
    Eq.trans (hfr3 .Fr (by decide) (by decide)) eS2F
  have eS3V : S3 .V = rc w :=
    Eq.trans (hfr3 .V (by decide) (by decide)) eS2V
  have eS3Q : S3 .Qr = rc q :=
    Eq.trans (hfr3 .Qr (by decide) (by decide)) eS2Q
  have hD2 : Distinct4 K.V K.Qr K.S1 K.S2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hcmp2 : prog (.cmpV f (decide (p = u))) =
      cmpB .V .Qr .S1 .S2 some some id id (.cmpV f (decide (p = u)))
        (.rsV f (decide (p = u)) true) (.rsV f (decide (p = u)) false) :=
    rfl
  have hVapp : S3 .V = rc w ++ [] := by rw [eS3V, List.append_nil]
  have hQapp : S3 .Qr = rc q ++ [] := by rw [eS3Q, List.append_nil]
  have hVbb : IsBitBlock (some : Bool → Option Bool) (rc w) (rc w) := rfl
  have hQbb : IsBitBlock (some : Bool → Option Bool) (rc q) (rc q) := rfl
  have hVend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  have hQend : EndsBitBlock (some : Bool → Option Bool) ([] : List Bool) :=
    rfl
  obtain ⟨c2, v4, S4, hcV2, hcQ2, _, hrun4, hS4V, hS4Q, hS4S1, hS4S2,
    hfr4⟩ :=
    cmpB_run hcmp2 hD2 (rc w) (rc q) (rc w) [] (rc q) [] v3 S3 hVapp
      hQapp hVbb hQbb hVend hQend
  have eS4Q : S4 .Qr = (rc q).drop c2.length := by
    rw [hS4Q, List.append_nil]
  have eS4S2 : S4 .S2 = c2.reverse := by
    rw [hS4S2, hS3S2, List.map_id, List.append_nil]
  have hlab2 : (if rc w = rc q then Lab.rsV f (decide (p = u)) true else
      Lab.rsV f (decide (p = u)) false) =
      Lab.rsV f (decide (p = u)) (decide (q = w)) := by
    by_cases h : q = w
    · subst h
      simp
    · have hrc : rc w ≠ rc q := fun hrc => h (cv_k2_rc_eq.mp hrc).symm
      simp [hrc, h]
  rw [hlab2] at hrun4
  have eS4U : S4 .U = rc u :=
    Eq.trans (hfr4 .U (by decide) (by decide) (by decide) (by decide)) eS3U
  have eS4F : S4 .Fr = (rc p).drop c1.length :=
    Eq.trans (hfr4 .Fr (by decide) (by decide) (by decide) (by decide)) eS3F
  have hrsHp2 : prog (.rsV f (decide (p = u)) (decide (q = w))) =
      moveB .S1 .V some id (.rsV f (decide (p = u)) (decide (q = w)))
        (.clSV f (decide (p = u) && decide (q = w))) := rfl
  have hta2 : (.S1 : K) ≠ .V := by decide
  have hSt4 : S4 .S1 = (c2.map id).reverse ++ ([] : List Bool) := by
    rw [hS4S1, eS3S1]
  obtain ⟨v5, S5, hrun5, hS5S1, hS5V, hfr5⟩ :=
    moveB_restore hrsHp2 hta2 hdt hga (rc w) c2 (rc w) [] [] v4 S4 hVbb
      hcV2 hSt4 hS4V hVend
  have eS5V : S5 .V = rc w := by rw [hS5V, List.append_nil]
  have eS5Q : S5 .Qr = (rc q).drop c2.length :=
    Eq.trans (hfr5 .Qr (by decide) (by decide)) eS4Q
  have eS5S2 : S5 .S2 = c2.reverse :=
    Eq.trans (hfr5 .S2 (by decide) (by decide)) eS4S2
  have eS5U : S5 .U = rc u :=
    Eq.trans (hfr5 .U (by decide) (by decide)) eS4U
  have eS5F : S5 .Fr = (rc p).drop c1.length :=
    Eq.trans (hfr5 .Fr (by decide) (by decide)) eS4F
  have hclsvHp : prog (.clSV f (decide (p = u) && decide (q = w))) =
      moveB .S2 .Junk some id (.clSV f (decide (p = u) && decide (q = w)))
        (.clFst (f || (decide (p = u) && decide (q = w)))) := rfl
  have hclsvNe : (.S2 : K) ≠ .Junk := by decide
  obtain ⟨v6, S6, hrun6, hS6S2, _, hfr6⟩ :=
    move_run hclsvHp hclsvNe v5 S5
  have hlenS2b : (S5 .S2).length = c2.length := by
    rw [eS5S2, List.length_reverse]
  rw [hlenS2b] at hrun6
  have eS6U : S6 .U = rc u :=
    Eq.trans (hfr6 .U (by decide) (by decide)) eS5U
  have eS6V : S6 .V = rc w :=
    Eq.trans (hfr6 .V (by decide) (by decide)) eS5V
  have eS6S1 : S6 .S1 = [] :=
    Eq.trans (hfr6 .S1 (by decide) (by decide)) hS5S1
  have eS6F : S6 .Fr = (rc p).drop c1.length :=
    Eq.trans (hfr6 .Fr (by decide) (by decide)) eS5F
  have eS6Q : S6 .Qr = (rc q).drop c2.length :=
    Eq.trans (hfr6 .Qr (by decide) (by decide)) eS5Q
  have hclfHp : prog (.clFst (f || (decide (p = u) && decide (q = w)))) =
      moveB .Fr .Junk some id
        (.clFst (f || (decide (p = u) && decide (q = w))))
        (.clSnd (f || (decide (p = u) && decide (q = w)))) := rfl
  have hclfNe : (.Fr : K) ≠ .Junk := by decide
  obtain ⟨v7, S7, hrun7, hS7F, _, hfr7⟩ :=
    move_run hclfHp hclfNe v6 S6
  have hlenF : (S6 .Fr).length = (rc p).length - c1.length := by
    rw [eS6F, List.length_drop]
  rw [hlenF] at hrun7
  have eS7U : S7 .U = rc u :=
    Eq.trans (hfr7 .U (by decide) (by decide)) eS6U
  have eS7V : S7 .V = rc w :=
    Eq.trans (hfr7 .V (by decide) (by decide)) eS6V
  have eS7S1 : S7 .S1 = [] :=
    Eq.trans (hfr7 .S1 (by decide) (by decide)) eS6S1
  have eS7S2 : S7 .S2 = [] :=
    Eq.trans (hfr7 .S2 (by decide) (by decide)) hS6S2
  have eS7Q : S7 .Qr = (rc q).drop c2.length :=
    Eq.trans (hfr7 .Qr (by decide) (by decide)) eS6Q
  have hclqHp : prog (.clSnd (f || (decide (p = u) && decide (q = w)))) =
      moveB .Qr .Junk some id
        (.clSnd (f || (decide (p = u) && decide (q = w))))
        (.pr (f || (decide (p = u) && decide (q = w)))) := rfl
  have hclqNe : (.Qr : K) ≠ .Junk := by decide
  obtain ⟨v8, S8, hrun8, hS8Q, _, hfr8⟩ :=
    move_run hclqHp hclqNe v7 S7
  have hlenQ : (S7 .Qr).length = (rc q).length - c2.length := by
    rw [eS7Q, List.length_drop]
  rw [hlenQ] at hrun8
  have hfin : (f || (decide (p = u) && decide (q = w))) =
      (f || decide (p = u ∧ q = w)) := by
    by_cases h1 : p = u <;> by_cases h2 : q = w <;> simp_all
  rw [hfin] at hrun8
  have hrun12 := Run.trans hrun1 hrun2
  have hrun123 := Run.trans hrun12 hrun3
  have hrun1234 := Run.trans hrun123 hrun4
  have hrun12345 := Run.trans hrun1234 hrun5
  have hrun123456 := Run.trans hrun12345 hrun6
  have hrun1234567 := Run.trans hrun123456 hrun7
  have hrun12345678 := Run.trans hrun1234567 hrun8
  have hcLe1 : c1.length ≤ (rc p).length := cv_k2_prefix_len hcF1
  have hcLe2 : c2.length ≤ (rc q).length := cv_k2_prefix_len hcQ2
  have hle : RunLe prog (3 * (rc p).length + 3 * (rc q).length + 8)
      ⟨some (.cmpU f), v, St⟩
      ⟨some (.pr (f || decide (p = u ∧ q = w))), v8, S8⟩ :=
    Run.le hrun12345678 (by omega)
  have eS8U : S8 .U = rc u :=
    Eq.trans (hfr8 .U (by decide) (by decide)) eS7U
  have eS8V : S8 .V = rc w :=
    Eq.trans (hfr8 .V (by decide) (by decide)) eS7V
  have eS8F : S8 .Fr = [] :=
    Eq.trans (hfr8 .Fr (by decide) (by decide)) hS7F
  have eS8S1 : S8 .S1 = [] :=
    Eq.trans (hfr8 .S1 (by decide) (by decide)) eS7S1
  have eS8S2 : S8 .S2 = [] :=
    Eq.trans (hfr8 .S2 (by decide) (by decide)) eS7S2
  have hframe : ∀ k, k ≠ .U → k ≠ .V → k ≠ .Fr → k ≠ .Qr → k ≠ .S1 →
      k ≠ .S2 → k ≠ .Junk → S8 k = St k := by
    intro k hUk hVk hFk hQk hS1k hS2k hJk
    calc S8 k = S7 k := hfr8 k hQk hJk
      _ = S6 k := hfr7 k hFk hJk
      _ = S5 k := hfr6 k hS2k hJk
      _ = S4 k := hfr5 k hS1k hVk
      _ = S3 k := hfr4 k hVk hQk hS1k hS2k
      _ = S2 k := hfr3 k hS2k hJk
      _ = S1 k := hfr2 k hS1k hUk
      _ = St k := hfr1 k hUk hFk hS1k hS2k
  exact ⟨v8, S8, hle, eS8U, eS8V, eS8F, hS8Q, eS8S1, eS8S2, hframe⟩

private theorem cv_k3_mem_true : ∀ (n : ℕ), n ≠ 0 → true ∈ encodeNat n := by
  intro n
  refine Nat.strong_induction_on n (fun n ih hn => ?_)
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hn]
  cases hd : decide (n % 2 = 1) with
  | true =>
      rw [List.mem_cons]
      exact Or.inl rfl
  | false =>
      have hmod : n % 2 ≠ 1 := by
        intro hcon
        rw [hcon] at hd
        simp at hd
      have h2pos : n / 2 ≠ 0 := by omega
      have h2lt : n / 2 < n := by omega
      have hmem := ih (n / 2) h2lt h2pos
      rw [List.mem_cons]
      exact Or.inr hmem

private theorem cv_k3_dec_full (e : Bool) :
    ∀ (bs acc : List Bool), true ∈ bs → ∀ (v : Bool) (St : ∀ _ : K, List Bool),
      St .J = bs → St .D = acc →
      ∃ v' S', RunLe prog (acc.length + 2 * bs.length + 1) ⟨some (.dec₁ e), v, St⟩
        ⟨some (.skRd e), v', S'⟩ ∧ S' .J = acc.reverse ++ decBits bs ∧ S' .D = [] ∧
        ∀ k, k ≠ .J → k ≠ .D → S' k = St k := by
  intro bs
  induction bs with
  | nil =>
      intro acc h v St _ _
      simp at h
  | cons b u ih =>
      intro acc h v St hJ hD
      cases b with
      | true =>
          clear h ih
          have hpop : TM2.stepAux (prog (.dec₁ e)) v St =
              TM2.stepAux (.branch id (.goto fun _ => .dec₂ e)
                (.push .D (fun _ => true) (.goto fun _ => .dec₁ e)))
                ((St .J).head?.getD true) (Function.update St .J (St .J).tail) := rfl
          have hDne : K.D ≠ K.J := by decide
          revert hJ
          cases u with
          | nil =>
              intro hJ
              have hstep1 : TM2.stepAux (prog (.dec₁ e)) v St =
                  ⟨some (.dec₂ e), true, Function.update St .J []⟩ := by
                rw [hpop, hJ]
                rfl
              have r1 : Run prog 1 ⟨some (.dec₁ e), v, St⟩
                  ⟨some (.dec₂ e), true, Function.update St .J []⟩ :=
                Run.single hstep1
              have hS1D : Function.update St .J [] .D = acc := by
                rw [Function.update_of_ne hDne]
                exact hD
              have hpeek : TM2.stepAux (prog (.dec₂ e)) true
                  (Function.update St .J []) =
                  ⟨some (.dec₃ e), false, Function.update St .J []⟩ := by
                have hpk : TM2.stepAux (prog (.dec₂ e)) true
                    (Function.update St .J []) =
                    TM2.stepAux (.branch id
                      (.push .J (fun _ => false) (.goto fun _ => .dec₃ e))
                      (.goto fun _ => .dec₃ e))
                      (Option.isSome (List.head? ((Function.update St .J []) K.J)))
                      (Function.update St .J []) := rfl
                rw [hpk, Function.update_self]
                rfl
              have r2 : Run prog 1 ⟨some (.dec₂ e), true, Function.update St .J []⟩
                  ⟨some (.dec₃ e), false, Function.update St .J []⟩ :=
                Run.single hpeek
              have hmv := move_run (l := .dec₃ e) (next := .skRd e) (a := .D) (b := .J)
                (rfl : prog (.dec₃ e) = moveB .D .J some id (.dec₃ e) (.skRd e)) hDne
                false (Function.update St .J [])
              obtain ⟨v', S', rmove, hD', hJ', hkeep'⟩ := hmv
              rw [hS1D] at rmove hJ'
              rw [Function.update_self] at hJ'
              have hlen : (true :: ([] : List Bool)).length = 1 := rfl
              have hdec : decBits (true :: ([] : List Bool)) = [] := rfl
              refine ⟨v', S',
                (Run.trans r1 (Run.trans r2 rmove)).le (by omega), ?_, hD', ?_⟩
              · simp only [hJ', hdec]
              · intro k hkJ hkD
                rw [hkeep' k hkD hkJ]
                exact Function.update_of_ne hkJ _ _
          | cons b' u' =>
              intro hJ
              have hstep1 : TM2.stepAux (prog (.dec₁ e)) v St =
                  ⟨some (.dec₂ e), true, Function.update St .J (b' :: u')⟩ := by
                rw [hpop, hJ]
                rfl
              have r1 : Run prog 1 ⟨some (.dec₁ e), v, St⟩
                  ⟨some (.dec₂ e), true, Function.update St .J (b' :: u')⟩ :=
                Run.single hstep1
              have hS1D : Function.update St .J (b' :: u') .D = acc := by
                rw [Function.update_of_ne hDne]
                exact hD
              have hpeek : TM2.stepAux (prog (.dec₂ e)) true
                  (Function.update St .J (b' :: u')) =
                  ⟨some (.dec₃ e), true,
                    Function.update (Function.update St .J (b' :: u')) .J
                      (false :: b' :: u')⟩ := by
                have hpk : TM2.stepAux (prog (.dec₂ e)) true
                    (Function.update St .J (b' :: u')) =
                    TM2.stepAux (.branch id
                      (.push .J (fun _ => false) (.goto fun _ => .dec₃ e))
                      (.goto fun _ => .dec₃ e))
                      (Option.isSome (List.head? ((Function.update St .J (b' :: u')) K.J)))
                      (Function.update St .J (b' :: u')) := rfl
                rw [hpk, Function.update_self]
                rfl
              have r2 : Run prog 1 ⟨some (.dec₂ e), true, Function.update St .J (b' :: u')⟩
                  ⟨some (.dec₃ e), true,
                    Function.update (Function.update St .J (b' :: u')) .J
                      (false :: b' :: u')⟩ :=
                Run.single hpeek
              have hS2D : Function.update (Function.update St .J (b' :: u')) .J
                  (false :: b' :: u') .D = acc := by
                rw [Function.update_of_ne hDne]
                exact hS1D
              have hS2J : Function.update (Function.update St .J (b' :: u')) .J
                  (false :: b' :: u') .J = false :: b' :: u' :=
                Function.update_self _ _ _
              have hmv := move_run (l := .dec₃ e) (next := .skRd e) (a := .D) (b := .J)
                (rfl : prog (.dec₃ e) = moveB .D .J some id (.dec₃ e) (.skRd e)) hDne
                true (Function.update (Function.update St .J (b' :: u')) .J
                  (false :: b' :: u'))
              obtain ⟨v', S', rmove, hD', hJ', hkeep'⟩ := hmv
              rw [hS2D] at rmove hJ'
              rw [hS2J] at hJ'
              have hlen : (true :: b' :: u').length = (b' :: u').length + 1 := rfl
              have hdec : decBits (true :: b' :: u') = false :: b' :: u' := by
                simp [decBits]
              refine ⟨v', S',
                (Run.trans r1 (Run.trans r2 rmove)).le (by omega), ?_, hD', ?_⟩
              · simp only [hJ', hdec]
              · intro k hkJ hkD
                rw [hkeep' k hkD hkJ, Function.update_of_ne hkJ,
                  Function.update_of_ne hkJ]
      | false =>
          have hmem : true ∈ u := by simpa using h
          have hpop : TM2.stepAux (prog (.dec₁ e)) v St =
              TM2.stepAux (.branch id (.goto fun _ => .dec₂ e)
                (.push .D (fun _ => true) (.goto fun _ => .dec₁ e)))
                ((St .J).head?.getD true) (Function.update St .J (St .J).tail) := rfl
          have hDne : K.D ≠ K.J := by decide
          have hJD : K.J ≠ K.D := by decide
          have hstep1 : TM2.stepAux (prog (.dec₁ e)) v St =
              ⟨some (.dec₁ e), false,
                Function.update (Function.update St .J u) .D
                  (true :: (Function.update St .J u) K.D)⟩ := by
            rw [hpop, hJ]
            rfl
          have r1 : Run prog 1 ⟨some (.dec₁ e), v, St⟩
              ⟨some (.dec₁ e), false,
                Function.update (Function.update St .J u) .D
                  (true :: (Function.update St .J u) K.D)⟩ :=
            Run.single hstep1
          have hS1J : Function.update (Function.update St .J u) .D
              (true :: (Function.update St .J u) K.D) .J = u := by
            rw [Function.update_of_ne hJD]
            exact Function.update_self _ _ _
          have hS1D : Function.update (Function.update St .J u) .D
              (true :: (Function.update St .J u) K.D) .D = true :: acc := by
            rw [Function.update_self, Function.update_of_ne hDne, hD]
          obtain ⟨v', S', rIH, hJ', hD', hkeep'⟩ :=
            ih (true :: acc) hmem false
              (Function.update (Function.update St .J u) .D
                (true :: (Function.update St .J u) K.D)) hS1J hS1D
          have hlen1 : (true :: acc).length = acc.length + 1 := rfl
          have hlen2 : (false :: u).length = u.length + 1 := rfl
          have hdec : decBits (false :: u) = [true] ++ decBits u := rfl
          obtain ⟨n, hn, rn⟩ := rIH
          refine ⟨v', S', (Run.trans r1 rn).le (by omega), ?_, hD', ?_⟩
          · simp only [hJ', List.reverse_cons, List.append_assoc, hdec]
          · intro k hkJ hkD
            rw [hkeep' k hkJ hkD, Function.update_of_ne hkD, Function.update_of_ne hkJ]

/-- **One decrement.** From `dec₁ e` with $J$ holding the binary encoding of $n + 1$ (least
significant bit on top) and $D$ empty, the machine reaches `skRd e` within
$2|\mathrm{enc}(n + 1)| + 3$ steps, with $J$ holding the encoding of $n$, $D$ empty, and every
other stack kept. -/
theorem dec_run (e : Bool) (n : ℕ) (v : Bool) (St : ∀ _ : K, List Bool)
    (hJ : St .J = encodeNat (n + 1)) (hD : St .D = []) :
    ∃ v' S', RunLe prog (2 * (encodeNat (n + 1)).length + 3) ⟨some (.dec₁ e), v, St⟩
      ⟨some (.skRd e), v', S'⟩ ∧ S' .J = encodeNat n ∧ S' .D = [] ∧
      ∀ k, k ≠ .J → k ≠ .D → S' k = St k := by
  obtain ⟨v', S', rle, hJ', hD', hkeep'⟩ :=
    cv_k3_dec_full e (encodeNat (n + 1)) [] (cv_k3_mem_true (n + 1) (by omega)) v St
      hJ hD
  have hnil : ([] : List Bool).length = 0 := rfl
  have hrr : ∀ X : List Bool, ([] : List Bool).reverse ++ X = X := fun X => rfl
  refine ⟨v', S', rle.mono (by omega), ?_, hD', hkeep'⟩
  rw [hJ', decBits_encodeNat, hrr]

/-- **Skipping a table entry.** From `skRd e` with $A$ holding the frame of the register
contents of $u$ followed by a rest, and $S_3$, $S_4$ empty, the machine reaches `lk e` in exactly
$3|rc(u)| + 3$ steps, with $A$ holding the rest, the frame pushed reversed onto $T$, and every
other stack kept. -/
theorem skip_run (e : Bool) (u : ℕ) (rest : List Bool) (v : Bool) (St : ∀ _ : K, List Bool)
    (hA : St .A = delimit (rc u) ++ rest) (h3 : St .S3 = []) (h4 : St .S4 = []) :
    ∃ v' S', Run prog (3 * (rc u).length + 3) ⟨some (.skRd e), v, St⟩ ⟨some (.lk e), v', S'⟩ ∧
      S' .A = rest ∧ S' .T = (delimit (rc u)).reverse ++ St .T ∧
      ∀ k, k ≠ .A → k ≠ .T → S' k = St k := by
  obtain ⟨v₁, S₁, r1, hA_1, hS3_1, fr1⟩ :=
    read_frame (l := .skRd e) (good := .skMv e) (bad := .no)
      (a := .A) (b := .S3) rfl (by decide) (rc u) rest v St hA h3
  obtain ⟨v₂, S₂, r2, hS3mv, hS4mv, fr2⟩ :=
    move_run (l := .skMv e) (next := .skEmit e) (a := .S3) (b := .S4)
      rfl (by decide) v₁ S₁
  have hS4_1 : S₁ .S4 = [] := by
    rw [fr1 .S4 (by decide) (by decide), h4]
  have hS4_2 : S₂ .S4 = rc u := by
    rw [hS4mv, hS3_1, List.reverse_reverse, hS4_1, List.append_nil]
  have hA_2 : S₂ .A = rest := by
    rw [fr2 .A (by decide) (by decide), hA_1]
  have hT_2 : S₂ .T = St .T := by
    rw [fr2 .T (by decide) (by decide), fr1 .T (by decide) (by decide)]
  obtain ⟨v₃, S₃, r3, hS4em, hTem, fr3⟩ :=
    emit_run (l := .skEmit e) (next := .lk e) (a := .S4) (b := .T)
      rfl (by decide) v₂ S₂
  have hT_3 : S₃ .T = (delimit (rc u)).reverse ++ St .T := by
    rw [hTem, hS4_2, hT_2]
  have hA_3 : S₃ .A = rest := by
    rw [fr3 .A (by decide) (by decide), hA_2]
  have L1 : (S₁ .S3).length = (rc u).length := by
    rw [hS3_1, List.length_reverse]
  have L2 : (S₂ .S4).length = (rc u).length := by
    rw [hS4_2]
  rw [L1] at r2
  rw [L2] at r3
  refine ⟨v₃, S₃, Run.of_eq (Run.trans (Run.trans r1 r2) r3) (by ring),
    hA_3, hT_3, ?_⟩
  intro k hkA hkT
  by_cases h3' : k = .S3
  · subst h3'
    rw [fr3 .S3 (by decide) (by decide), hS3mv, h3]
  · by_cases h4' : k = .S4
    · subst h4'
      rw [hS4em, h4]
    · rw [fr3 _ h4' hkT, fr2 _ h3' h4', fr1 _ hkA h3']

/-- **Copying a table entry.** From `cpRd e` with $A$ holding the frame of the register contents
of $u$ followed by a rest, and $S_3$, $S_4$ and the value register of $e$ empty, the machine
reaches `tblRs e` in exactly $3|rc(u)| + 3$ steps, with $A$ holding the rest, the frame pushed
reversed onto $T$, the register holding the contents of $u$, and every other stack kept. -/
theorem copy_run (e : Bool) (u : ℕ) (rest : List Bool) (v : Bool) (St : ∀ _ : K, List Bool)
    (hA : St .A = delimit (rc u) ++ rest) (h3 : St .S3 = []) (h4 : St .S4 = [])
    (hr : St (reg e) = []) :
    ∃ v' S', Run prog (3 * (rc u).length + 3) ⟨some (.cpRd e), v, St⟩
      ⟨some (.tblRs e), v', S'⟩ ∧ S' .A = rest ∧ S' .T = (delimit (rc u)).reverse ++ St .T ∧
      S' (reg e) = rc u ∧ ∀ k, k ≠ .A → k ≠ .T → k ≠ reg e → S' k = St k := by
  have hregA : reg e ≠ .A := by cases e <;> decide
  have hAreg : .A ≠ reg e := by cases e <;> decide
  have h3reg : .S3 ≠ reg e := by cases e <;> decide
  have hreg3 : reg e ≠ .S3 := by cases e <;> decide
  have hreg4 : reg e ≠ .S4 := by cases e <;> decide
  have hTreg : .T ≠ reg e := by cases e <;> decide
  have hregT : reg e ≠ .T := by cases e <;> decide
  obtain ⟨v₁, S₁, r1, hA_1, hS3_1, fr1⟩ :=
    read_frame (l := .cpRd e) (good := .cpSplit e) (bad := .no)
      (a := .A) (b := .S3) rfl (by decide) (rc u) rest v St hA h3
  have hS4_1 : S₁ .S4 = [] := by
    rw [fr1 .S4 (by decide) (by decide), h4]
  have hreg_1 : S₁ (reg e) = [] := by
    rw [fr1 (reg e) hregA hreg3, hr]
  have hmap : ((rc u).reverse).map id = (rc u).reverse := by simp
  have hS3map : S₁ .S3 = ((rc u).reverse).map id ++ [] := by
    rw [hS3_1, hmap, List.append_nil]
  obtain ⟨S₂, r2, hS3sp, hregsp, hS4sp, fr2⟩ :=
    splitB_run (M := prog) (a := .S3) (b := reg e) (c := .S4)
      (d := (some : Bool → Option Bool)) (gb := (id : Bool → Bool))
      (gc := (id : Bool → Bool)) (self := .cpSplit e) (next := .cpEmit e)
      rfl h3reg (by decide) hreg4 (id : Bool → Bool) (fun bit => rfl)
      ((rc u).reverse) [] v₁ S₁ rfl hS3map
  have hreg_2 : S₂ (reg e) = rc u := by
    rw [hregsp, hmap, List.reverse_reverse, hreg_1, List.append_nil]
  have hS4_2 : S₂ .S4 = rc u := by
    rw [hS4sp, hmap, List.reverse_reverse, hS4_1, List.append_nil]
  have hA_2 : S₂ .A = rest := by
    rw [fr2 .A (by decide) hAreg (by decide), hA_1]
  have hT_2 : S₂ .T = St .T := by
    rw [fr2 .T (by decide) hTreg (by decide), fr1 .T (by decide) (by decide)]
  obtain ⟨v₃, S₃, r3, hS4em, hTem, fr3⟩ :=
    emit_run (l := .cpEmit e) (next := .tblRs e) (a := .S4) (b := .T)
      rfl (by decide) false S₂
  have hT_3 : S₃ .T = (delimit (rc u)).reverse ++ St .T := by
    rw [hTem, hS4_2, hT_2]
  have hA_3 : S₃ .A = rest := by
    rw [fr3 .A (by decide) (by decide), hA_2]
  have hreg_3 : S₃ (reg e) = rc u := by
    rw [fr3 (reg e) hreg4 hregT, hreg_2]
  have L1 : ((rc u).reverse).length = (rc u).length := by
    rw [List.length_reverse]
  have L2 : (S₂ .S4).length = (rc u).length := by
    rw [hS4_2]
  rw [L1] at r2
  rw [L2] at r3
  refine ⟨v₃, S₃, Run.of_eq (Run.trans (Run.trans r1 r2) r3) (by ring),
    hA_3, hT_3, hreg_3, ?_⟩
  intro k hkA hkT hkreg
  by_cases h3' : k = .S3
  · subst h3'
    rw [fr3 .S3 (by decide) (by decide), hS3sp, h3]
  · by_cases h4' : k = .S4
    · subst h4'
      rw [hS4em, h4]
    · rw [fr3 _ h4' hkT, fr2 _ h3' hkreg h4', fr1 _ hkA h3']

/-! ### Loops -/

/-- **The domain-value loop.** From `el f` with $E$ holding a raw value list $q$, $R$ the
register contents of $u$, and $Y$ and the comparison scratch stacks empty, the machine reaches,
within $8|q| + 2$ steps, `domEmit` if $q$ decodes to a list $D$ and $f$ holds or $u \in D$, and
`no` otherwise; on acceptance $E$, $Y$ and the scratch stacks are empty, $R$ is kept, and every
other stack except the sink is kept. -/
theorem el_run (f : Bool) (u : ℕ) : ∀ (q : List Bool) (v : Bool) (St : ∀ _ : K, List Bool),
    St .E = q → St .R = rc u → St .Y = [] → St .S1 = [] → St .S2 = [] →
    ∃ v' S', RunLe prog (8 * q.length + 2) ⟨some (.el f), v, St⟩
      ⟨some (match memRaw u q with | some b => if f || b then .domEmit else .no
                                   | none => .no), v', S'⟩ ∧
      ∀ b, memRaw u q = some b → (f || b) = true → S' .E = [] ∧ S' .R = rc u ∧ S' .Y = [] ∧
        S' .S1 = [] ∧ S' .S2 = [] ∧
        ∀ k, k ≠ .E → k ≠ .Y → k ≠ .S1 → k ≠ .S2 → k ≠ .Junk → S' k = St k := by
  suffices hkey : ∀ (n : ℕ) (f : Bool) (q : List Bool) (v : Bool)
      (St : ∀ _ : K, List Bool), q.length ≤ n → St .E = q → St .R = rc u →
      St .Y = [] → St .S1 = [] → St .S2 = [] →
      ∃ v' S', RunLe prog (8 * q.length + 2) ⟨some (.el f), v, St⟩
        ⟨some (match memRaw u q with | some b => if f || b then .domEmit else .no
                                     | none => .no), v', S'⟩ ∧
        ∀ b, memRaw u q = some b → (f || b) = true → S' .E = [] ∧ S' .R = rc u ∧
          S' .Y = [] ∧ S' .S1 = [] ∧ S' .S2 = [] ∧
          ∀ k, k ≠ .E → k ≠ .Y → k ≠ .S1 → k ≠ .S2 → k ≠ .Junk → S' k = St k by
    intro q v St hE hR hY h1 h2
    exact hkey q.length f q v St le_rfl hE hR hY h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f q v St hlen hE hR hY h1 h2
    cases hU : undelimit q with
    | none =>
      clear ih hlen
      by_cases hnil : q = []
      · subst hnil
        clear hU
        have hmem : memRaw u [] = some false := memRaw_nil u
        obtain ⟨v1, r1⟩ := empty_run (l := .el f)
          (l₀ := if f then .domEmit else .no) (l₁ := .elRd f) (k := .E) rfl v St
        have hcond : St .E = [] := hE
        rw [ite_eq_left hcond] at r1
        have hlab : (match memRaw u [] with
            | some b => if f || b then Lab.domEmit else Lab.no
            | none => Lab.no) = (if f then Lab.domEmit else Lab.no) := by
          rw [hmem]
          cases f <;> rfl
        rw [hlab]
        refine ⟨v1, St, Run.le r1 (by decide), ?_⟩
        intro _ _ _
        exact ⟨hE, hR, hY, h1, h2, fun k _ _ _ _ _ => rfl⟩
      · have hmem : memRaw u q = none :=
          memRaw_of_undelimit_none hnil hU
        have hEne : St .E ≠ [] := by
          rw [hE]
          exact hnil
        obtain ⟨v1, r1⟩ := empty_run (l := .el f)
          (l₀ := if f then .domEmit else .no) (l₁ := .elRd f) (k := .E) rfl v St
        rw [ite_eq_right hEne] at r1
        have hund : undelimit (St .E) = none := by
          rw [hE]
          exact hU
        obtain ⟨v2, S2, rbad⟩ := read_bad (l := .elRd f) (good := .elNrm f)
          (bad := .no) (a := .E) (b := .Y) rfl (by decide) v1 St hund
        have hlab : (match memRaw u q with
            | some b => if f || b then Lab.domEmit else Lab.no
            | none => Lab.no) = Lab.no := by
          rw [hmem]
        rw [hlab]
        have hle1 : RunLe prog 1 ⟨some (.el f), v, St⟩
            ⟨some (.elRd f), v1, St⟩ := Run.le r1 le_rfl
        have hrun := RunLe.trans hle1 rbad
        have hlenE : (St .E).length = q.length := by
          rw [hE]
        rw [hlenE] at hrun
        refine ⟨v2, S2, hrun.mono ?_, ?_⟩
        · have hpos : 1 ≤ q.length := by
            cases q with
            | nil => exact absurd rfl hnil
            | cons hd tl => clear hnil; simp
          omega
        · intro b hb _
          rw [hmem] at hb
          cases hb
    | some val =>
      obtain ⟨e, r⟩ := val
      have hqq : q = delimit e ++ r :=
        (Cslib.CookLevin.undelimit_eq_some_iff q e r).mp hU
      have hEeq : St .E = delimit e ++ r := hE.trans hqq
      have hdel_ne : delimit e ≠ [] := by
        cases e with
        | nil => simp [delimit]
        | cons hd tl => simp [delimit]
      have hEne : St .E ≠ [] := by
        rw [hEeq]
        cases hde : delimit e with
        | nil => exact absurd hde hdel_ne
        | cons hd tl => clear hde; simp
      obtain ⟨v1, r1⟩ := empty_run (l := .el f)
        (l₀ := if f then .domEmit else .no) (l₁ := .elRd f) (k := .E) rfl v St
      rw [ite_eq_right hEne] at r1
      obtain ⟨v2, S2, r2, hE2, hY2, fr2⟩ := read_frame (l := .elRd f)
        (good := .elNrm f) (bad := .no) (a := .E) (b := .Y) rfl (by decide) e r v1
        St hEeq hY
      obtain ⟨v3, S3, r3, hY3, fr3⟩ :=
        nrm_run (l := .elNrm f) (next := .elCmp f) (k := .Y) rfl e v2 S2 hY2
      have hR2 : S2 .R = rc u := by
        rw [fr2 .R (by decide) (by decide)]
        exact hR
      have hR3 : S3 .R = rc u := by
        rw [fr3 .R (by decide)]
        exact hR2
      have h12 : S2 .S1 = [] := by
        rw [fr2 .S1 (by decide) (by decide)]
        exact h1
      have h13 : S3 .S1 = [] := by
        rw [fr3 .S1 (by decide)]
        exact h12
      have h22 : S2 .S2 = [] := by
        rw [fr2 .S2 (by decide) (by decide)]
        exact h2
      have h23 : S3 .S2 = [] := by
        rw [fr3 .S2 (by decide)]
        exact h22
      obtain ⟨v4, S4, r4, hR4, hY4, h14, h24, fr4⟩ :=
        cmpEl_run f u (decodeNat e) v3 S3 hR3 hY3 h13 h23
      have hE3 : S3 .E = r := by
        rw [fr3 .E (by decide)]
        exact hE2
      have hE4 : S4 .E = r := by
        rw [fr4 .E (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hE3
      have hq_len : q.length = 2 * e.length + 1 + r.length := by
        rw [hqq, List.length_append, length_delimit]
      have hr_lt : r.length < q.length := by
        omega
      have hr_lt_n : r.length < n := by
        omega
      obtain ⟨v5, S5, r5, hsucc⟩ := ih r.length hr_lt_n
        (f || decide (u = decodeNat e)) r v4 S4 le_rfl hE4 hR4 hY4 h14 h24
      have hmemq : memRaw u q =
          (memRaw u r).map (decide (decodeNat e = u) || ·) := by
        rw [hqq, memRaw_delimit]
      cases hmr : memRaw u r with
      | none =>
        clear hsucc
        have hqn : memRaw u q = none := by
          simp [hmemq, hmr]
        have hlab_r : (match memRaw u r with
            | some b => if (f || decide (u = decodeNat e)) || b then Lab.domEmit else Lab.no
            | none => Lab.no) = Lab.no := by
          rw [hmr]
        have hlab_q : (match memRaw u q with
            | some b => if f || b then Lab.domEmit else Lab.no
            | none => Lab.no) = Lab.no := by
          rw [hqn]
        rw [hlab_r] at r5
        rw [hlab_q]
        have hle1 : RunLe prog 1 ⟨some (.el f), v, St⟩
            ⟨some (.elRd f), v1, St⟩ := Run.le r1 le_rfl
        have hle2 : RunLe prog (e.length + 1) ⟨some (.elRd f), v1, St⟩
            ⟨some (.elNrm f), v2, S2⟩ := Run.le r2 le_rfl
        have hle3 : RunLe prog 1 ⟨some (.elNrm f), v2, S2⟩
            ⟨some (.elCmp f), v3, S3⟩ := Run.le r3 le_rfl
        have hpref := RunLe.trans (RunLe.trans (RunLe.trans hle1 hle2) hle3) r4
        have hrun := RunLe.trans hpref r5
        refine ⟨v5, S5, hrun.mono ?_, ?_⟩
        · by_cases he : e = []
          · subst he
            have h0 : (rc (decodeNat [])).length = 0 := by
              have hnorm : normalizeNat ([] : List Bool) = [] := by
                simp [normalizeNat]
              have hr := reverse_normalizeNat ([] : List Bool)
              rw [hnorm] at hr
              rw [← hr]
              simp
            omega
          · have hrc := cv_rc_decodeNat_length_le e
            have hpos : 1 ≤ e.length := by
              cases e with
              | nil => exact absurd rfl he
              | cons hd tl => clear he; simp
            omega
        · intro b hb _
          rw [hqn] at hb
          cases hb
      | some b0 =>
        have hqsome : memRaw u q =
            some (decide (decodeNat e = u) || b0) := by
          simp [hmemq, hmr]
        have hdec : decide (decodeNat e = u) =
            decide (u = decodeNat e) := by
          by_cases h : u = decodeNat e
          · have h' : decodeNat e = u := h.symm
            rw [decide_eq_true h', decide_eq_true h]
          · have h' : ¬decodeNat e = u := fun hh => h hh.symm
            rw [decide_eq_false h', decide_eq_false h]
        have hbool : ((f || decide (u = decodeNat e)) || b0) =
            (f || (decide (decodeNat e = u) || b0)) := by
          rw [← hdec]
          cases f <;> cases b0 <;> cases (decide (decodeNat e = u)) <;> rfl
        have hlab : (match memRaw u r with
            | some b => if (f || decide (u = decodeNat e)) || b then Lab.domEmit else Lab.no
            | none => Lab.no) = (match memRaw u q with
            | some b => if f || b then Lab.domEmit else Lab.no
            | none => Lab.no) := by
          simp only [hmr, hqsome, hbool]
        rw [hlab] at r5
        have hle1 : RunLe prog 1 ⟨some (.el f), v, St⟩
            ⟨some (.elRd f), v1, St⟩ := Run.le r1 le_rfl
        have hle2 : RunLe prog (e.length + 1) ⟨some (.elRd f), v1, St⟩
            ⟨some (.elNrm f), v2, S2⟩ := Run.le r2 le_rfl
        have hle3 : RunLe prog 1 ⟨some (.elNrm f), v2, S2⟩
            ⟨some (.elCmp f), v3, S3⟩ := Run.le r3 le_rfl
        have hpref := RunLe.trans (RunLe.trans (RunLe.trans hle1 hle2) hle3) r4
        have hrun := RunLe.trans hpref r5
        refine ⟨v5, S5, hrun.mono ?_, ?_⟩
        · by_cases he : e = []
          · subst he
            have h0 : (rc (decodeNat [])).length = 0 := by
              have hnorm : normalizeNat ([] : List Bool) = [] := by
                simp [normalizeNat]
              have hr := reverse_normalizeNat ([] : List Bool)
              rw [hnorm] at hr
              rw [← hr]
              simp
            omega
          · have hrc := cv_rc_decodeNat_length_le e
            have hpos : 1 ≤ e.length := by
              cases e with
              | nil => exact absurd rfl he
              | cons hd tl => clear he; simp
            omega
        · intro b hb hf
          have hb_eq : b = (decide (decodeNat e = u) || b0) := by
            rw [hqsome] at hb
            exact (Option.some_inj.mp hb).symm
          have hf' : ((f || decide (u = decodeNat e)) || b0) = true := by
            rw [hbool, ← hb_eq]
            exact hf
          obtain ⟨hE5, hR5, hY5, h15, h25, fr5⟩ := hsucc b0 hmr hf'
          refine ⟨hE5, hR5, hY5, h15, h25, ?_⟩
          intro k hkE hkY hk1 hk2 hkJ
          by_cases hkR : k = .R
          · subst hkR
            rw [hR5, hR]
          · have h54 : S5 k = S4 k := fr5 k hkE hkY hk1 hk2 hkJ
            have h43 : S4 k = S3 k := fr4 k hkR hkY hk1 hk2 hkJ
            have h32 : S3 k = S2 k := fr3 k hkY
            have h21 : S2 k = St k := fr2 k hkE hkY
            rw [h54, h43, h32, h21]

private theorem cv_l2b_tbl_snoc (pre : List ℕ) (v : ℕ) :
    tbl (pre ++ [v]) = tbl pre ++ delimit (rc v) := by
  unfold tbl
  induction pre with
  | nil => simp
  | cons a as ih => simp [ih]

private theorem cv_l2b_emit_tbl (pre : List ℕ) (v : ℕ) :
    (delimit (rc v)).reverse ++ (tbl pre).reverse =
      (tbl (pre ++ [v])).reverse := by
  rw [cv_l2b_tbl_snoc, List.reverse_append]

/-- **The domain phase.** From `dom` with $D_p$ holding a raw domain list $p$, $W$ a raw
certificate $w$, $Z$ the reversed table of values $\mathit{pre}$, $A$ empty and the work stacks
of the phase empty, the machine reaches, within $8(|p| + |w| + 1) + |\mathrm{tbl}(\mathit{pre})|$
steps, `con` if
`domCheck p w` succeeds and `no` otherwise; on success with values $a$, $A$ holds the table of
$\mathit{pre}$ followed by $a$, $W$ is empty, and every stack other than $D_p$, $W$, $Z$, $A$
and the sink is kept. -/
theorem dom_run : ∀ (p w : List Bool) (pre : List ℕ) (v : Bool) (St : ∀ _ : K, List Bool),
    St .Dp = p → St .W = w → St .Z = (tbl pre).reverse → St .A = [] → St .Rv = [] →
    St .E = [] → St .R = [] → St .Y = [] → St .S1 = [] → St .S2 = [] →
    ∃ v' S', RunLe prog (8 * (p.length + w.length + 1) + (tbl pre).length) ⟨some .dom, v, St⟩
      ⟨some (if (domCheck p w).isSome then .con else .no), v', S'⟩ ∧
      ∀ a, domCheck p w = some a → S' .A = tbl (pre ++ a) ∧ S' .W = [] ∧
        ∀ k, k ≠ .Dp → k ≠ .W → k ≠ .Z → k ≠ .A → k ≠ .Junk → S' k = St k := by
  have key : ∀ (n : ℕ) (p w : List Bool), p.length + w.length = n →
      ∀ (pre : List ℕ) (v : Bool) (St : ∀ _ : K, List Bool),
      St .Dp = p → St .W = w → St .Z = (tbl pre).reverse →
      St .A = [] → St .Rv = [] → St .E = [] → St .R = [] → St .Y = [] →
      St .S1 = [] → St .S2 = [] →
      ∃ (v' : Bool) (S' : ∀ _ : K, List Bool),
      RunLe prog (8 * (p.length + w.length + 1) + (tbl pre).length)
        ⟨some .dom, v, St⟩
        ⟨some (if (domCheck p w).isSome then .con else .no), v', S'⟩ ∧
        ∀ a, domCheck p w = some a → S' .A = tbl (pre ++ a) ∧ S' .W = [] ∧
          ∀ k, k ≠ .Dp → k ≠ .W → k ≠ .Z → k ≠ .A → k ≠ .Junk → S' k = St k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p w hlen pre v St hDp hW hZ hA hRv hE hR hY hS1 hS2
      obtain ⟨v₀, r0⟩ := empty_run (l := .dom) (l₀ := .certEnd) (l₁ := .domRd)
        (k := .Dp) rfl v St
      by_cases hp : p = []
      · subst hp
        have hif0 : (if St .Dp = [] then Lab.certEnd else Lab.domRd) = Lab.certEnd := by simp [hDp]
        rw [hif0] at r0
        obtain ⟨v₁, r1⟩ := empty_run (l := .certEnd) (l₀ := .tblMv) (l₁ := .no)
          (k := .W) rfl v₀ St
        by_cases hw : w = []
        · subst hw
          have hif1 : (if St .W = [] then Lab.tblMv else Lab.no) = Lab.tblMv := by simp [hW]
          rw [hif1] at r1
          obtain ⟨v₂, S₂, r2, _hZem, hAmv, fr2⟩ :=
            move_run (l := .tblMv) (next := .con) (a := .Z) (b := .A)
              rfl (by decide) v₁ St
          have hZlen : (St .Z).length = (tbl pre).length := by
            rw [hZ, List.length_reverse]
          rw [hZlen] at r2
          have hA2 : S₂ .A = tbl pre := by
            rw [hAmv, hZ, List.reverse_reverse, hA, List.append_nil]
          have hdc : domCheck [] [] = some [] := by
            simp [domCheck_nil]
          have hlab : (if (domCheck [] []).isSome then (.con : Lab) else .no) =
              .con := by
            rw [hdc]
            decide
          have hrun : RunLe prog (8 * (([] : List Bool).length +
              ([] : List Bool).length + 1) + (tbl pre).length)
              ⟨some .dom, v, St⟩ ⟨some .con, v₂, S₂⟩ :=
            Run.le (Run.trans (Run.trans r0 r1) r2) (by simp; omega)
          have hsucc : ∀ a, domCheck [] [] = some a → S₂ .A = tbl (pre ++ a) ∧
              S₂ .W = [] ∧ ∀ k, k ≠ .Dp → k ≠ .W → k ≠ .Z → k ≠ .A →
              k ≠ .Junk → S₂ k = St k := by
            intro a ha
            rw [hdc] at ha
            cases ha
            refine ⟨?_, ?_, ?_⟩
            · rw [hA2, List.append_nil]
            · rw [fr2 .W (by decide) (by decide), hW]
            · intro k _ _ hkZ hkA _
              exact fr2 k hkZ hkA
          rw [hlab]
          exact ⟨v₂, S₂, hrun, hsucc⟩
        · have hif1 : (if St .W = [] then Lab.tblMv else Lab.no) = Lab.no := by simp [hW, hw]
          rw [hif1] at r1
          have hdc : domCheck [] w = none := by
            simp [domCheck_nil, hw]
          have hlab : (if (domCheck [] w).isSome then (.con : Lab) else .no) =
              .no := by
            rw [hdc]
            decide
          have hrun : RunLe prog (8 * (([] : List Bool).length +
              w.length + 1) + (tbl pre).length) ⟨some .dom, v, St⟩
              ⟨some .no, v₁, St⟩ :=
            Run.le (Run.trans r0 r1) (by simp; omega)
          rw [hlab]
          refine ⟨v₁, St, hrun, ?_⟩
          intro a ha
          rw [hdc] at ha
          simp at ha
      · have hif0 : (if St .Dp = [] then Lab.certEnd else Lab.domRd) =
          Lab.domRd := by
          simp [hDp, hp]
        rw [hif0] at r0
        cases hup : undelimit p with
        | none =>
          have hdc : domCheck p w = none :=
            domCheck_of_undelimit_none hp hup
          have hbad : undelimit (St .Dp) = none := by
            rw [hDp]
            exact hup
          obtain ⟨v₁, S₁, r1⟩ := read_bad (l := .domRd) (good := .domMv)
            (bad := .no) (a := .Dp) (b := .Rv) rfl (by decide) v₀ St hbad
          have hDplen : (St .Dp).length = p.length := by
            rw [hDp]
          rw [hDplen] at r1
          have hlab : (if (domCheck p w).isSome then (.con : Lab) else .no) =
              .no := by
            rw [hdc]
            decide
          have g0 : RunLe prog 1 ⟨some .dom, v, St⟩ ⟨some .domRd, v₀, St⟩ :=
            Run.le r0 (by omega)
          have hrun : RunLe prog (8 * (p.length + w.length + 1) +
              (tbl pre).length) ⟨some .dom, v, St⟩ ⟨some .no, v₁, S₁⟩ :=
            (RunLe.trans g0 r1).mono (by omega)
          rw [hlab]
          refine ⟨v₁, S₁, hrun, ?_⟩
          intro a ha
          rw [hdc] at ha
          simp at ha
        | some val =>
          obtain ⟨q, p'⟩ := val
          have hp_eq : p = delimit q ++ p' :=
            (Cslib.CookLevin.undelimit_eq_some_iff p q p').mp hup
          subst hp_eq
          obtain ⟨v₁, S₁, r1, hDp1, hRv1, fr1⟩ :=
            read_frame (l := .domRd) (good := .domMv) (bad := .no)
              (a := .Dp) (b := .Rv) rfl (by decide) q p' v₀ St hDp hRv
          have hE1 : S₁ .E = [] := by
            rw [fr1 .E (by decide) (by decide), hE]
          obtain ⟨v₂, S₂, r2, hRv2, hE2, fr2⟩ :=
            move_run (l := .domMv) (next := .certRd) (a := .Rv) (b := .E)
              rfl (by decide) v₁ S₁
          have hRvlen : (S₁ .Rv).length = q.length := by
            rw [hRv1, List.length_reverse]
          rw [hRvlen] at r2
          have hE2' : S₂ .E = q := by
            rw [hE2, hRv1, List.reverse_reverse, hE1, List.append_nil]
          have hW2 : S₂ .W = St .W := by
            rw [fr2 .W (by decide) (by decide), fr1 .W (by decide) (by decide)]
          have hR2 : S₂ .R = [] := by
            rw [fr2 .R (by decide) (by decide), fr1 .R (by decide) (by decide),
              hR]
          have hDp2 : S₂ .Dp = p' := by
            rw [fr2 .Dp (by decide) (by decide), hDp1]
          have hZ2 : S₂ .Z = (tbl pre).reverse := by
            rw [fr2 .Z (by decide) (by decide), fr1 .Z (by decide) (by decide),
              hZ]
          have hY2 : S₂ .Y = [] := by
            rw [fr2 .Y (by decide) (by decide), fr1 .Y (by decide) (by decide),
              hY]
          have hS12 : S₂ .S1 = [] := by
            rw [fr2 .S1 (by decide) (by decide), fr1 .S1 (by decide) (by decide),
              hS1]
          have hS22 : S₂ .S2 = [] := by
            rw [fr2 .S2 (by decide) (by decide), fr1 .S2 (by decide) (by decide),
              hS2]
          have hA2 : S₂ .A = [] := by
            rw [fr2 .A (by decide) (by decide), fr1 .A (by decide) (by decide),
              hA]
          cases huw : undelimit w with
          | none =>
            have hdc : domCheck (delimit q ++ p') w = none := by
              rw [domCheck_delimit, huw]
            have huw2 : undelimit (S₂ .W) = none := by
              rw [hW2, hW]
              exact huw
            obtain ⟨v₃, S₃, r3⟩ := read_bad (l := .certRd) (good := .certNrm)
              (bad := .no) (a := .W) (b := .R) rfl (by decide) v₂ S₂ huw2
            have hWlen : (S₂ .W).length = w.length := by
              rw [hW2, hW]
            rw [hWlen] at r3
            have hlab : (if (domCheck (delimit q ++ p') w).isSome then
                (.con : Lab) else .no) = .no := by
              rw [hdc]
              decide
            have g0 : RunLe prog 1 ⟨some .dom, v, St⟩
                ⟨some .domRd, v₀, St⟩ := Run.le r0 (by omega)
            have g1 : RunLe prog (q.length + 1) ⟨some .domRd, v₀, St⟩
                ⟨some .domMv, v₁, S₁⟩ := Run.le r1 (by omega)
            have g2 : RunLe prog (q.length + 1) ⟨some .domMv, v₁, S₁⟩
                ⟨some .certRd, v₂, S₂⟩ := Run.le r2 (by omega)
            have hrun : RunLe prog (8 * ((delimit q ++ p').length + w.length +
                1) + (tbl pre).length) ⟨some .dom, v, St⟩
                ⟨some .no, v₃, S₃⟩ := by
              have htot := RunLe.trans (RunLe.trans (RunLe.trans g0 g1) g2) r3
              have hplen : (delimit q ++ p').length =
                  2 * q.length + 1 + p'.length := by
                rw [List.length_append, length_delimit]
              have hle : 1 + (q.length + 1) + (q.length + 1) + (w.length + 1) ≤
                  8 * ((delimit q ++ p').length + w.length + 1) +
                  (tbl pre).length := by
                omega
              exact htot.mono hle
            rw [hlab]
            refine ⟨v₃, S₃, hrun, ?_⟩
            intro a ha
            rw [hdc] at ha
            simp at ha
          | some val =>
            obtain ⟨e, w'⟩ := val
            have hw_eq : w = delimit e ++ w' :=
              (Cslib.CookLevin.undelimit_eq_some_iff w e w').mp huw
            subst hw_eq
            have hW2' : S₂ .W = delimit e ++ w' := by
              rw [hW2, hW]
            obtain ⟨v₃, S₃, r3, hW3, hR3, fr3⟩ :=
              read_frame (l := .certRd) (good := .certNrm) (bad := .no)
                (a := .W) (b := .R) rfl (by decide) e w' v₂ S₂ hW2' hR2
            obtain ⟨v₄, S₄, r4, hR4, fr4⟩ :=
              nrm_run (l := .certNrm) (next := .el false) (k := .R) rfl e v₃
                S₃ hR3
            have hE4 : S₄ .E = q := by
              rw [fr4 .E (by decide), fr3 .E (by decide) (by decide), hE2']
            have hY4 : S₄ .Y = [] := by
              rw [fr4 .Y (by decide), fr3 .Y (by decide) (by decide), hY2]
            have hS14 : S₄ .S1 = [] := by
              rw [fr4 .S1 (by decide), fr3 .S1 (by decide) (by decide), hS12]
            have hS24 : S₄ .S2 = [] := by
              rw [fr4 .S2 (by decide), fr3 .S2 (by decide) (by decide), hS22]
            obtain ⟨v₅, S₅, r5, hfr5⟩ :=
              el_run false (decodeNat e) q v₄ S₄ hE4 hR4 hY4 hS14 hS24
            cases hmem : memRaw (decodeNat e) q with
            | none =>
              have hif5 : (match memRaw (decodeNat e) q with
                  | some b => if false || b then Lab.domEmit else Lab.no
                  | none => Lab.no) = Lab.no := by simp [hmem]
              rw [hif5] at r5
              have hdc : domCheck (delimit q ++ p') (delimit e ++ w') =
                  none := by
                simp [domCheck_delimit, huw, hmem]
              have hlab : (if (domCheck (delimit q ++ p')
                  (delimit e ++ w')).isSome then (.con : Lab) else .no) =
                  .no := by
                rw [hdc]
                decide
              have g0 : RunLe prog 1 ⟨some .dom, v, St⟩
                  ⟨some .domRd, v₀, St⟩ := Run.le r0 (by omega)
              have g1 : RunLe prog (q.length + 1) ⟨some .domRd, v₀, St⟩
                  ⟨some .domMv, v₁, S₁⟩ := Run.le r1 (by omega)
              have g2 : RunLe prog (q.length + 1) ⟨some .domMv, v₁, S₁⟩
                  ⟨some .certRd, v₂, S₂⟩ := Run.le r2 (by omega)
              have g3 : RunLe prog (e.length + 1) ⟨some .certRd, v₂, S₂⟩
                  ⟨some .certNrm, v₃, S₃⟩ := Run.le r3 (by omega)
              have g4 : RunLe prog 1 ⟨some .certNrm, v₃, S₃⟩
                  ⟨some (.el false), v₄, S₄⟩ := Run.le r4 (by omega)
              have hrun : RunLe prog (8 * ((delimit q ++ p').length +
                  (delimit e ++ w').length + 1) + (tbl pre).length)
                  ⟨some .dom, v, St⟩ ⟨some .no, v₅, S₅⟩ := by
                have htot := RunLe.trans (RunLe.trans (RunLe.trans
                  (RunLe.trans (RunLe.trans g0 g1) g2) g3) g4) r5
                have hplen : (delimit q ++ p').length =
                    2 * q.length + 1 + p'.length := by
                  rw [List.length_append, length_delimit]
                have hwlen : (delimit e ++ w').length =
                    2 * e.length + 1 + w'.length := by
                  rw [List.length_append, length_delimit]
                have hle : 1 + (q.length + 1) + (q.length + 1) + (e.length + 1) +
                    1 + (8 * q.length + 2) ≤ 8 * ((delimit q ++ p').length +
                    (delimit e ++ w').length + 1) + (tbl pre).length := by
                  omega
                exact htot.mono hle
              rw [hlab]
              refine ⟨v₅, S₅, hrun, ?_⟩
              intro a ha
              rw [hdc] at ha
              simp at ha
            | some b =>
              cases b with
              | false =>
                have hif5 : (match memRaw (decodeNat e) q with
                    | some b => if false || b then Lab.domEmit else Lab.no
                    | none => Lab.no) = Lab.no := by simp [hmem]
                rw [hif5] at r5
                have hdc : domCheck (delimit q ++ p') (delimit e ++ w') =
                    none := by
                  simp [domCheck_delimit, huw, hmem]
                have hlab : (if (domCheck (delimit q ++ p')
                    (delimit e ++ w')).isSome then (.con : Lab) else .no) =
                    .no := by
                  rw [hdc]
                  decide
                have g0 : RunLe prog 1 ⟨some .dom, v, St⟩
                    ⟨some .domRd, v₀, St⟩ := Run.le r0 (by omega)
                have g1 : RunLe prog (q.length + 1) ⟨some .domRd, v₀, St⟩
                    ⟨some .domMv, v₁, S₁⟩ := Run.le r1 (by omega)
                have g2 : RunLe prog (q.length + 1) ⟨some .domMv, v₁, S₁⟩
                    ⟨some .certRd, v₂, S₂⟩ := Run.le r2 (by omega)
                have g3 : RunLe prog (e.length + 1) ⟨some .certRd, v₂, S₂⟩
                    ⟨some .certNrm, v₃, S₃⟩ := Run.le r3 (by omega)
                have g4 : RunLe prog 1 ⟨some .certNrm, v₃, S₃⟩
                    ⟨some (.el false), v₄, S₄⟩ := Run.le r4 (by omega)
                have hrun : RunLe prog (8 * ((delimit q ++ p').length +
                    (delimit e ++ w').length + 1) + (tbl pre).length)
                    ⟨some .dom, v, St⟩ ⟨some .no, v₅, S₅⟩ := by
                  have htot := RunLe.trans (RunLe.trans (RunLe.trans
                    (RunLe.trans (RunLe.trans g0 g1) g2) g3) g4) r5
                  have hplen : (delimit q ++ p').length =
                      2 * q.length + 1 + p'.length := by
                    rw [List.length_append, length_delimit]
                  have hwlen : (delimit e ++ w').length =
                      2 * e.length + 1 + w'.length := by
                    rw [List.length_append, length_delimit]
                  have hle : 1 + (q.length + 1) + (q.length + 1) +
                      (e.length + 1) + 1 + (8 * q.length + 2) ≤
                      8 * ((delimit q ++ p').length +
                      (delimit e ++ w').length + 1) + (tbl pre).length := by
                    omega
                  exact htot.mono hle
                rw [hlab]
                refine ⟨v₅, S₅, hrun, ?_⟩
                intro a ha
                rw [hdc] at ha
                simp at ha
              | true =>
                have hif5 : (match memRaw (decodeNat e) q with
                    | some b => if false || b then Lab.domEmit else Lab.no
                    | none => Lab.no) = Lab.domEmit := by simp [hmem]
                rw [hif5] at r5
                obtain ⟨hE5, hR5, hY5, hS15, hS25, fr5⟩ :=
                  hfr5 true hmem (by decide)
                have hZ5 : S₅ .Z = (tbl pre).reverse := by
                  rw [fr5 .Z (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr4 .Z (by decide),
                    fr3 .Z (by decide) (by decide), hZ2]
                obtain ⟨v₆, S₆, r6, hR6, hZ6, fr6⟩ :=
                  emit_run (l := .domEmit) (next := .dom) (a := .R) (b := .Z)
                    rfl (by decide) v₅ S₅
                have hRlen : (S₅ .R).length = (rc (decodeNat e)).length := by
                  rw [hR5]
                rw [hRlen] at r6
                have hZ6' : S₆ .Z = (tbl (pre ++ [decodeNat e])).reverse := by
                  rw [hZ6, hR5, hZ5, cv_l2b_emit_tbl]
                have hDp6 : S₆ .Dp = p' := by
                  rw [fr6 .Dp (by decide) (by decide),
                    fr5 .Dp (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr4 .Dp (by decide),
                    fr3 .Dp (by decide) (by decide), hDp2]
                have hW6 : S₆ .W = w' := by
                  rw [fr6 .W (by decide) (by decide),
                    fr5 .W (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr4 .W (by decide), hW3]
                have hA6 : S₆ .A = [] := by
                  rw [fr6 .A (by decide) (by decide),
                    fr5 .A (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr4 .A (by decide),
                    fr3 .A (by decide) (by decide), hA2]
                have hRv6 : S₆ .Rv = [] := by
                  rw [fr6 .Rv (by decide) (by decide),
                    fr5 .Rv (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr4 .Rv (by decide),
                    fr3 .Rv (by decide) (by decide), hRv2]
                have hE6 : S₆ .E = [] := by
                  rw [fr6 .E (by decide) (by decide), hE5]
                have hY6 : S₆ .Y = [] := by
                  rw [fr6 .Y (by decide) (by decide), hY5]
                have hS16 : S₆ .S1 = [] := by
                  rw [fr6 .S1 (by decide) (by decide), hS15]
                have hS26 : S₆ .S2 = [] := by
                  rw [fr6 .S2 (by decide) (by decide), hS25]
                have hlt : p'.length + w'.length < n := by
                  have hplen : (delimit q ++ p').length =
                      2 * q.length + 1 + p'.length := by
                    rw [List.length_append, length_delimit]
                  have hwlen : (delimit e ++ w').length =
                      2 * e.length + 1 + w'.length := by
                    rw [List.length_append, length_delimit]
                  omega
                obtain ⟨v₇, S₇, r7, hsucc7⟩ :=
                  ih (p'.length + w'.length) hlt p' w' rfl
                    (pre ++ [decodeNat e]) v₆ S₆ hDp6 hW6 hZ6' hA6 hRv6 hE6
                    hR6 hY6 hS16 hS26
                have hdc : domCheck (delimit q ++ p') (delimit e ++ w') =
                    (domCheck p' w').map (decodeNat e :: ·) := by
                  simp [domCheck_delimit, huw, hmem]
                have hsome : (domCheck (delimit q ++ p')
                    (delimit e ++ w')).isSome = (domCheck p' w').isSome := by
                  cases h' : domCheck p' w' <;> simp [hdc, h']
                have g0 : RunLe prog 1 ⟨some .dom, v, St⟩
                    ⟨some .domRd, v₀, St⟩ := Run.le r0 (by omega)
                have g1 : RunLe prog (q.length + 1) ⟨some .domRd, v₀, St⟩
                    ⟨some .domMv, v₁, S₁⟩ := Run.le r1 (by omega)
                have g2 : RunLe prog (q.length + 1) ⟨some .domMv, v₁, S₁⟩
                    ⟨some .certRd, v₂, S₂⟩ := Run.le r2 (by omega)
                have g3 : RunLe prog (e.length + 1) ⟨some .certRd, v₂, S₂⟩
                    ⟨some .certNrm, v₃, S₃⟩ := Run.le r3 (by omega)
                have g4 : RunLe prog 1 ⟨some .certNrm, v₃, S₃⟩
                    ⟨some (.el false), v₄, S₄⟩ := Run.le r4 (by omega)
                have g6 : RunLe prog ((rc (decodeNat e)).length + 1)
                    ⟨some .domEmit, v₅, S₅⟩ ⟨some .dom, v₆, S₆⟩ :=
                  Run.le r6 (by omega)
                have hrun : RunLe prog (8 * ((delimit q ++ p').length +
                    (delimit e ++ w').length + 1) + (tbl pre).length)
                    ⟨some .dom, v, St⟩
                    ⟨some (if (domCheck p' w').isSome then .con else .no), v₇,
                      S₇⟩ := by
                  have h01 := RunLe.trans g0 g1
                  have h012 := RunLe.trans h01 g2
                  have h0123 := RunLe.trans h012 g3
                  have h01234 := RunLe.trans h0123 g4
                  have h012345 := RunLe.trans h01234 r5
                  have h0123456 := RunLe.trans h012345 g6
                  have htot := RunLe.trans h0123456 r7
                  have htbl : (tbl (pre ++ [decodeNat e])).length =
                      (tbl pre).length + (2 * (rc (decodeNat e)).length + 1) := by
                    rw [cv_l2b_tbl_snoc, List.length_append, length_delimit]
                  have hrc := cv_rc_decodeNat_length_le e
                  have hplen : (delimit q ++ p').length =
                      2 * q.length + 1 + p'.length := by
                    rw [List.length_append, length_delimit]
                  have hwlen : (delimit e ++ w').length =
                      2 * e.length + 1 + w'.length := by
                    rw [List.length_append, length_delimit]
                  have hle : 1 + (q.length + 1) + (q.length + 1) +
                      (e.length + 1) + 1 + (8 * q.length + 2) +
                      ((rc (decodeNat e)).length + 1) +
                      (8 * (p'.length + w'.length + 1) +
                      (tbl (pre ++ [decodeNat e])).length) ≤
                      8 * ((delimit q ++ p').length +
                      (delimit e ++ w').length + 1) + (tbl pre).length := by
                    omega
                  exact htot.mono hle
                rw [hsome]
                refine ⟨v₇, S₇, hrun, ?_⟩
                intro a ha
                rw [hdc] at ha
                cases h' : domCheck p' w' with
                | none =>
                  simp [h'] at ha
                | some a' =>
                  have ha2 : decodeNat e :: a' = a := by simpa [h'] using ha
                  subst ha2
                  obtain ⟨hA7, hW7, hfr7⟩ := hsucc7 a' h'
                  refine ⟨?_, hW7, ?_⟩
                  · rw [hA7]
                    simp [List.append_assoc]
                  · intro k hkDp hkW hkZ hkA hkJunk
                    rw [hfr7 k hkDp hkW hkZ hkA hkJunk]
                    by_cases hRk : k = .R
                    · subst hRk
                      rw [hR6, hR]
                    by_cases hEk : k = .E
                    · subst hEk
                      rw [hE6, hE]
                    by_cases hYk : k = .Y
                    · subst hYk
                      rw [hY6, hY]
                    by_cases hS1k : k = .S1
                    · subst hS1k
                      rw [hS16, hS1]
                    by_cases hS2k : k = .S2
                    · subst hS2k
                      rw [hS26, hS2]
                    by_cases hRvk : k = .Rv
                    · subst hRvk
                      rw [hRv6, hRv]
                    rw [fr6 k hRk hkZ, fr5 k hEk hYk hS1k hS2k hkJunk,
                      fr4 k hRk, fr3 k hkW hRk, fr2 k hRvk hEk, fr1 k hkDp hRvk]
  intro p w pre v St hDp hW hZ hA hRv hE hR hY hS1 hS2
  exact key _ p w rfl pre v St hDp hW hZ hA hRv hE hR hY hS1 hS2

private theorem cv_l3_tbl_cons (u : ℕ) (rest : List ℕ) :
    tbl (u :: rest) = delimit (rc u) ++ tbl rest := by
  simp [tbl]

private theorem cv_l3_tbl_append (l₁ l₂ : List ℕ) :
    tbl (l₁ ++ l₂) = tbl l₁ ++ tbl l₂ := by
  simp [tbl]

private theorem cv_l3_tbl_nil : tbl [] = [] := rfl

private theorem cv_l3_encodeNat_nil (j : ℕ) :
    encodeNat j = [] ↔ j = 0 := by
  constructor
  · intro h
    by_contra hj
    have hc :=
      MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hj
    rw [h] at hc
    simp at hc
  · intro h
    subst h
    rfl

private theorem cv_l3_T_push (pre : List ℕ) (u : ℕ) :
    (delimit (rc u)).reverse ++ (tbl pre).reverse =
      (tbl (pre ++ [u])).reverse := by
  rw [cv_l3_tbl_append, cv_l3_tbl_cons, cv_l3_tbl_nil]
  simp [List.reverse_append]

private theorem cv_l3_rc_le_tbl (pre : List ℕ) (u : ℕ)
    (rest : List ℕ) :
    (rc u).length ≤ (tbl (pre ++ u :: rest)).length := by
  rw [cv_l3_tbl_append, cv_l3_tbl_cons]
  simp [List.length_append, length_delimit]
  omega

private theorem cv_l3_encodeNat_mono (n : ℕ) :
    (encodeNat n).length ≤ (encodeNat (n + 1)).length := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le_size (by omega)

/-- **The table walk.** From `lk e` with $J$ holding the binary encoding of $j$, $A$ the table of
$\mathit{as}$, $T$ the reversed table of $\mathit{pre}$, and the value register of $e$, $D$,
$S_3$, $S_4$ empty, the machine reaches, within
$(|\mathit{as}| + 1)(2|\mathrm{enc}(j)| + 3|\mathrm{tbl}(\mathit{pre} \mathbin{+\!\!+}
\mathit{as})| + 8)$ steps, `tblRs e` if $j < |\mathit{as}|$ and `no` otherwise; in the first case
$A$ holds the table of the entries after $j$, $T$ the reversed table of $\mathit{pre}$ and the
entries up to $j$, the register holds the contents of entry $j$, $J$, $D$, $S_3$, $S_4$ are
empty, and every other stack except the sink is kept. -/
theorem walk_run (e : Bool) : ∀ (as pre : List ℕ) (j : ℕ) (v : Bool) (St : ∀ _ : K, List Bool),
    St .J = encodeNat j → St .A = tbl as → St .T = (tbl pre).reverse → St (reg e) = [] →
    St .D = [] → St .S3 = [] → St .S4 = [] →
    ∃ v' S', RunLe prog ((as.length + 1) *
        (2 * (encodeNat j).length + 3 * (tbl (pre ++ as)).length + 8)) ⟨some (.lk e), v, St⟩
      ⟨some (if j < as.length then .tblRs e else .no), v', S'⟩ ∧
      (j < as.length → S' .A = tbl (as.drop (j + 1)) ∧
        S' .T = (tbl (pre ++ as.take (j + 1))).reverse ∧ S' (reg e) = rc (as.getD j 0) ∧
        S' .J = [] ∧ S' .D = [] ∧ S' .S3 = [] ∧ S' .S4 = [] ∧
        ∀ k, k ≠ .J → k ≠ .A → k ≠ .T → k ≠ reg e → k ≠ .Junk → S' k = St k) := by
  intro as pre j
  revert as pre
  induction j with
  | zero =>
    intro as pre v St hJ hA hT hreg hD h3 h4
    cases as with
    | nil =>
      have hJnil : St .J = [] := by rw [hJ]; rfl
      obtain ⟨v₁, r1⟩ := empty_run (l := .lk e) (l₀ := .cpRd e)
        (l₁ := .dec₁ e) (k := .J) rfl v St
      rw [hJnil] at r1
      simp at r1
      have hAnil : St .A = [] := by rw [hA, cv_l3_tbl_nil]
      have hund : undelimit (St .A) = none := by
        rw [hAnil]
        rfl
      obtain ⟨v₂, S₂, r2⟩ := read_bad (l := .cpRd e)
        (good := .cpSplit e) (bad := .no) (a := .A)
        (b := .S3) rfl (by decide) v₁ St hund
      have r1le : RunLe prog 1 ⟨some (.lk e), v, St⟩
        ⟨some (.cpRd e), v₁, St⟩ := r1.le le_rfl
      have r12 := RunLe.trans r1le r2
      have hlab : (if 0 < ([ ] : List ℕ).length then
        Lab.tblRs e else Lab.no) = Lab.no := by simp
      refine ⟨v₂, S₂, ?_, ?_⟩
      · rw [hlab]
        apply r12.mono
        rw [hAnil]
        simp
      · intro hlt
        simp at hlt
    | cons u rest =>
      have hJnil : St .J = [] := by rw [hJ]; rfl
      obtain ⟨v₁, r1⟩ := empty_run (l := .lk e) (l₀ := .cpRd e)
        (l₁ := .dec₁ e) (k := .J) rfl v St
      have hif : (if St .J = [] then Lab.cpRd e else Lab.dec₁ e) =
        Lab.cpRd e := by simp [hJnil]
      rw [hif] at r1
      have hAfrm : St .A = delimit (rc u) ++ tbl rest := by
        rw [hA, cv_l3_tbl_cons]
      obtain ⟨v₂, S₂, r2, hA₂, hT₂, hreg₂, hkeep₂⟩ :=
        copy_run e u (tbl rest) v₁ St hAfrm h3 h4 hreg
      have r12run : Run prog (1 + (3 * (rc u).length + 3))
        ⟨some (.lk e), v, St⟩ ⟨some (.tblRs e), v₂, S₂⟩ :=
        Run.trans r1 r2
      have hpos : 0 < (u :: rest).length := by
        rw [List.length_cons]
        omega
      have hlab : (if 0 < (u :: rest).length then Lab.tblRs e
        else Lab.no) = Lab.tblRs e := by simp
      have hrc := cv_l3_rc_le_tbl pre u rest
      refine ⟨v₂, S₂, ?_, ?_⟩
      · rw [hlab]
        apply (r12run.le le_rfl).mono
        have h0 : encodeNat 0 = [] := rfl
        have hlen : (u :: rest).length = rest.length + 1 := rfl
        rw [hlen, h0]
        simp only [List.length_nil, mul_zero, zero_add, ge_iff_le]
        have h1 : (1 : ℕ) ≤ rest.length + 2 := by omega
        have hF : 3 * (rc u).length + 4 ≤
          3 * (tbl (pre ++ u :: rest)).length + 8 := by omega
        have hmul : 1 * (3 * (tbl (pre ++ u :: rest)).length + 8)
          ≤ (rest.length + 2) *
            (3 * (tbl (pre ++ u :: rest)).length + 8) :=
          Nat.mul_le_mul_right _ h1
        have heq : rest.length + 1 + 1 = rest.length + 2 := by omega
        rw [heq]
        omega
      · intro hlt
        have hdrop : (u :: rest).drop (0 + 1) = rest := by simp
        have htake : (u :: rest).take (0 + 1) = [u] := by simp
        have hget : (u :: rest).getD 0 0 = u := by simp
        have hTpush : S₂ .T = (tbl (pre ++ [u])).reverse := by
          rw [hT₂, hT, cv_l3_T_push]
        have hJ₂ : S₂ .J = [] := by
          have hj : S₂ .J = St .J := by
            apply hkeep₂
            · decide
            · decide
            · cases e <;> decide
          rw [hj, hJnil]
        have hD₂ : S₂ .D = [] := by
          have hd : S₂ .D = St .D := by
            apply hkeep₂
            · decide
            · decide
            · cases e <;> decide
          rw [hd, hD]
        have h3₂ : S₂ .S3 = [] := by
          have hs : S₂ .S3 = St .S3 := by
            apply hkeep₂
            · decide
            · decide
            · cases e <;> decide
          rw [hs, h3]
        have h4₂ : S₂ .S4 = [] := by
          have hs : S₂ .S4 = St .S4 := by
            apply hkeep₂
            · decide
            · decide
            · cases e <;> decide
          rw [hs, h4]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdrop, hA₂]
        · rw [htake, hTpush]
        · rw [hget, hreg₂]
        · exact hJ₂
        · exact hD₂
        · exact h3₂
        · exact h4₂
        · intro k hkJ hkA hkT hkreg hkj
          have hJne : k ≠ .J := hkJ
          have hAne : k ≠ .A := hkA
          have hTne : k ≠ .T := hkT
          have hrne : k ≠ reg e := hkreg
          by_cases hk3 : k = .S3
          · subst hk3
            rw [h3₂, h3]
          · by_cases hk4 : k = .S4
            · subst hk4
              rw [h4₂, h4]
            · by_cases hkD : k = .D
              · subst hkD
                rw [hD₂, hD]
              · exact hkeep₂ k hkA hkT hkreg
  | succ n ih =>
    intro as pre v St hJ hA hT hreg hD h3 h4
    cases as with
    | nil =>
      have hne : encodeNat (n + 1) ≠ [] := by
        intro h
        have hc := (cv_l3_encodeNat_nil (n + 1)).mp h
        omega
      have hJne : St .J ≠ [] := by rw [hJ]; exact hne
      obtain ⟨v₁, r1⟩ := empty_run (l := .lk e) (l₀ := .cpRd e)
        (l₁ := .dec₁ e) (k := .J) rfl v St
      simp [hJne] at r1
      obtain ⟨v₂, S₂, r2, hJ₂, hD₂, hkeep₂⟩ :=
        dec_run e n v₁ St hJ hD
      have hA₂ : S₂ .A = [] := by
        have ha : S₂ .A = St .A := hkeep₂ .A
          (by decide) (by decide)
        rw [ha, hA, cv_l3_tbl_nil]
      have hund : undelimit (S₂ .A) = none := by
        rw [hA₂]
        rfl
      obtain ⟨v₃, S₃, r3⟩ := read_bad (l := .skRd e)
        (good := .skMv e) (bad := .no) (a := .A)
        (b := .S3) rfl (by decide) v₂ S₂ hund
      have r1le : RunLe prog 1 ⟨some (.lk e), v, St⟩
        ⟨some (.dec₁ e), v₁, St⟩ := r1.le le_rfl
      have r123 := RunLe.trans r1le (RunLe.trans r2 r3)
      have hneg : ¬ (n + 1 < ([ ] : List ℕ).length) := by
        simp
      have hlab : (if n + 1 < ([ ] : List ℕ).length then
        Lab.tblRs e else Lab.no) = Lab.no := by simp
      refine ⟨v₃, S₃, ?_, ?_⟩
      · rw [hlab]
        apply r123.mono
        rw [hA₂]
        simp
        omega
      · intro hlt
        simp at hlt
    | cons u rest =>
      have hne : encodeNat (n + 1) ≠ [] := by
        intro h
        have hc := (cv_l3_encodeNat_nil (n + 1)).mp h
        omega
      have hJne : St .J ≠ [] := by rw [hJ]; exact hne
      obtain ⟨v₁, r1⟩ := empty_run (l := .lk e) (l₀ := .cpRd e)
        (l₁ := .dec₁ e) (k := .J) rfl v St
      have hif : (if St .J = [] then Lab.cpRd e else Lab.dec₁ e) =
        Lab.dec₁ e := by simp [hJne]
      rw [hif] at r1
      obtain ⟨v₂, S₂, r2, hJ₂, hD₂, hkeep₂⟩ :=
        dec_run e n v₁ St hJ hD
      have hA₂ : S₂ .A = delimit (rc u) ++ tbl rest := by
        have ha : S₂ .A = St .A := hkeep₂ .A
          (by decide) (by decide)
        rw [ha, hA, cv_l3_tbl_cons]
      have h3₂ : S₂ .S3 = [] := by
        have hs : S₂ .S3 = St .S3 := hkeep₂ .S3
          (by decide) (by decide)
        rw [hs, h3]
      have h4₂ : S₂ .S4 = [] := by
        have hs : S₂ .S4 = St .S4 := hkeep₂ .S4
          (by decide) (by decide)
        rw [hs, h4]
      obtain ⟨v₃, S₃, r3, hA₃, hT₃, hkeep₃⟩ :=
        skip_run e u (tbl rest) v₂ S₂ hA₂ h3₂ h4₂
      have hT₂ : S₂ .T = (tbl pre).reverse := by
        have ht : S₂ .T = St .T := hkeep₂ .T
          (by decide) (by decide)
        rw [ht, hT]
      have hT₃ : S₃ .T = (tbl (pre ++ [u])).reverse := by
        rw [hT₃, hT₂, cv_l3_T_push]
      have hJ₃ : S₃ .J = encodeNat n := by
        have hj : S₃ .J = S₂ .J := hkeep₃ .J
          (by decide) (by decide)
        rw [hj, hJ₂]
      have hreg₃ : S₃ (reg e) = [] := by
        have hr3 : S₃ (reg e) = S₂ (reg e) := by
          apply hkeep₃
          · cases e <;> decide
          · cases e <;> decide
        have hr2 : S₂ (reg e) = St (reg e) := by
          apply hkeep₂
          · cases e <;> decide
          · cases e <;> decide
        rw [hr3, hr2, hreg]
      have hD₃ : S₃ .D = [] := by
        have hd : S₃ .D = S₂ .D := hkeep₃ .D
          (by decide) (by decide)
        rw [hd, hD₂]
      have h3₃ : S₃ .S3 = [] := by
        have hs : S₃ .S3 = S₂ .S3 := hkeep₃ .S3
          (by decide) (by decide)
        rw [hs, h3₂]
      have h4₃ : S₃ .S4 = [] := by
        have hs : S₃ .S4 = S₂ .S4 := hkeep₃ .S4
          (by decide) (by decide)
        rw [hs, h4₂]
      obtain ⟨v₄, S₄, r4, hpost⟩ := ih rest (pre ++ [u])
        v₃ S₃ hJ₃ hA₃ hT₃ hreg₃ hD₃ h3₃ h4₃
      have hlen : (u :: rest).length = rest.length + 1 := rfl
      have hiff : (n < rest.length) ↔
        (n + 1 < (u :: rest).length) := by
        rw [hlen]
        omega
      have hlab : (if n < rest.length then Lab.tblRs e
        else Lab.no) =
        (if n + 1 < (u :: rest).length then Lab.tblRs e
          else Lab.no) := by
        by_cases hn : n < rest.length
        · have hn' : n + 1 < (u :: rest).length :=
            hiff.mp hn
          simp [hn]
        · have hn' : ¬ (n + 1 < (u :: rest).length) := by
            intro hc
            exact hn (hiff.mpr hc)
          simp [hn]
      rw [hlab] at r4
      have r1le : RunLe prog 1 ⟨some (.lk e), v, St⟩
        ⟨some (.dec₁ e), v₁, St⟩ := r1.le le_rfl
      have r3le : RunLe prog (3 * (rc u).length + 3)
        ⟨some (.skRd e), v₂, S₂⟩ ⟨some (.lk e), v₃, S₃⟩ :=
        r3.le le_rfl
      have r1234 := RunLe.trans r1le
        (RunLe.trans r2 (RunLe.trans r3le r4))
      have hrc := cv_l3_rc_le_tbl pre u rest
      have hmono := cv_l3_encodeNat_mono n
      have happ : (pre ++ [u]) ++ rest = pre ++ (u :: rest) := by
        simp [List.append_assoc]
      have htbl : (tbl ((pre ++ [u]) ++ rest)).length =
        (tbl (pre ++ u :: rest)).length := by rw [happ]
      refine ⟨v₄, S₄, ?_, ?_⟩
      · apply r1234.mono
        rw [hlen]
        have hFle : 2 * (encodeNat n).length +
          3 * (tbl ((pre ++ [u]) ++ rest)).length + 8 ≤
          2 * (encodeNat (n + 1)).length +
            3 * (tbl (pre ++ u :: rest)).length + 8 := by
          rw [htbl]
          omega
        have hcost : 1 + (2 * (encodeNat (n + 1)).length + 3) +
          (3 * (rc u).length + 3) ≤
          2 * (encodeNat (n + 1)).length +
            3 * (tbl (pre ++ u :: rest)).length + 8 := by
          omega
        have hmul : (rest.length + 1) *
          (2 * (encodeNat n).length +
            3 * (tbl ((pre ++ [u]) ++ rest)).length + 8) ≤
          (rest.length + 1) *
            (2 * (encodeNat (n + 1)).length +
              3 * (tbl (pre ++ u :: rest)).length + 8) :=
          Nat.mul_le_mul_left _ hFle
        have heq2 : (rest.length + 1 + 1) *
            (2 * (encodeNat (n + 1)).length +
              3 * (tbl (pre ++ u :: rest)).length + 8) =
            (rest.length + 1) *
              (2 * (encodeNat (n + 1)).length +
                3 * (tbl (pre ++ u :: rest)).length + 8) +
              (2 * (encodeNat (n + 1)).length +
                3 * (tbl (pre ++ u :: rest)).length + 8) := by ring
        omega
      · intro hlt
        have hn : n < rest.length := by
          rw [hlen] at hlt
          omega
        obtain ⟨hA₄, hT₄, hreg₄, hJ₄, hD₄, h3₄, h4₄, hkeep₄⟩ :=
          hpost hn
        have hdrop : (u :: rest).drop (n + 1 + 1) =
          rest.drop (n + 1) := by simp
        have htake : (u :: rest).take (n + 1 + 1) =
          u :: rest.take (n + 1) := by simp
        have hget : (u :: rest).getD (n + 1) 0 =
          rest.getD n 0 := by simp
        have happ2 : (pre ++ [u]) ++ rest.take (n + 1) =
          pre ++ (u :: rest).take (n + 1 + 1) := by
          simp [htake, List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdrop, hA₄]
        · rw [happ2] at hT₄
          exact hT₄
        · rw [hget, hreg₄]
        · exact hJ₄
        · exact hD₄
        · exact h3₄
        · exact h4₄
        · intro k hkJ hkA hkT hkreg hkj
          have h1 := hkeep₄ k
          have hS3T : S₃ .T = (tbl (pre ++ [u])).reverse := hT₃
          have hS3A : S₃ .A = tbl rest := hA₃
          have hS3J : S₃ .J = encodeNat n := hJ₃
          by_cases hk3 : k = .S3
          · subst hk3
            rw [h3₄, h3]
          · by_cases hk4 : k = .S4
            · subst hk4
              rw [h4₄, h4]
            · by_cases hkD : k = .D
              · subst hkD
                rw [hD₄, hD]
              · have hkJ3 : k ≠ .J := by
                  intro hc
                  subst hc
                  exact hkJ rfl
                have hkA3 : k ≠ .A := by
                  intro hc
                  subst hc
                  exact hkA rfl
                have hkT3 : k ≠ .T := by
                  intro hc
                  subst hc
                  exact hkT rfl
                have hkre3 : k ≠ reg e := by
                  intro hc
                  subst hc
                  exact hkreg rfl
                have hkj3 : k ≠ .Junk := hkj
                have heq := hkeep₄ k hkJ3 hkA3 hkT3 hkre3 hkj3
                rw [heq]
                by_cases hkJ2 : k = .J
                · subst hkJ2
                  exact absurd rfl hkJ
                · by_cases hkA2 : k = .A
                  · subst hkA2
                    exact absurd rfl hkA
                  · by_cases hkT2 : k = .T
                    · subst hkT2
                      exact absurd rfl hkT
                    · have e1 : S₃ k = S₂ k :=
                        hkeep₃ k hkA2 hkT2
                      have e2 : S₂ k = St k := by
                        by_cases hj2 : k = .J
                        · subst hj2
                          exact absurd rfl hkJ2
                        · by_cases hd2 : k = .D
                          · subst hd2
                            exact absurd rfl hkD
                          · exact hkeep₂ k hj2 hd2
                      rw [e1, e2]

/-- **The pair loop.** From `pr f` with $C$ holding a raw relation $r$, $U$ and $V$ the register
contents of $u$ and $w$, and the work stacks of the loop empty, the machine reaches, within
$16(|r| + 1) + |rc(u)| + |rc(w)|$ steps, `con` if $r$ decodes to a relation $P$ and $f$ holds or
$(u, w) \in P$, and `no` otherwise; on success $C$, $U$ and $V$ are empty and every other stack
except the sink is kept. -/
theorem pairs_run (f : Bool) (u w : ℕ) : ∀ (r : List Bool) (v : Bool) (St : ∀ _ : K, List Bool),
    St .C = r → St .U = rc u → St .V = rc w → St .Rv = [] → St .Pf = [] → St .Fr = [] →
    St .Qr = [] → St .S1 = [] → St .S2 = [] →
    ∃ v' S', RunLe prog (16 * (r.length + 1) + (rc u).length + (rc w).length)
      ⟨some (.pr f), v, St⟩
      ⟨some (match pairsRaw u w r with | some b => if f || b then .con else .no
                                       | none => .no), v', S'⟩ ∧
      ∀ b, pairsRaw u w r = some b → (f || b) = true → S' .C = [] ∧ S' .U = [] ∧ S' .V = [] ∧
        ∀ k, k ≠ .C → k ≠ .U → k ≠ .V → k ≠ .Junk → S' k = St k := by
  intro r v St hC hU hV hRv hPf hFr hQr hS1 hS2
  have aux : ∀ (n : ℕ) (f : Bool) (r : List Bool)
      (v : Bool) (St : ∀ _ : K, List Bool),
      St .C = r → St .U = rc u → St .V = rc w → St .Rv = [] →
      St .Pf = [] → St .Fr = [] → St .Qr = [] → St .S1 = [] →
      St .S2 = [] → r.length < n →
      ∃ v' S', RunLe prog (16 * (r.length + 1) + (rc u).length +
        (rc w).length) ⟨some (.pr f), v, St⟩
        ⟨some (match pairsRaw u w r with
          | some b => if f || b then .con else .no
          | none => .no), v', S'⟩ ∧
        ∀ b, pairsRaw u w r = some b → (f || b) = true →
          S' .C = [] ∧ S' .U = [] ∧ S' .V = [] ∧
          ∀ k, k ≠ .C → k ≠ .U → k ≠ .V → k ≠ .Junk →
            S' k = St k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f r v St hC hU hV hRv hPf hFr hQr hS1 hS2 hlt
      cases hrU : undelimit r with
      | some qr =>
        obtain ⟨q, r'⟩ := qr
        have hrEq : r = delimit q ++ r' :=
          (Cslib.CookLevin.undelimit_eq_some_iff r q r').mp hrU
        have hlenDel : (delimit q).length =
            2 * q.length + 1 := length_delimit q
        have hrLen : r.length = (delimit q).length +
            r'.length := by
          rw [hrEq, List.length_append]
        have hr'lt : r'.length < r.length := by omega
        have hrNe : r ≠ [] := by
          intro hcon
          have h0 : r.length = 0 := by simp [hcon]
          omega
        have hCne : St .C ≠ [] := by
          rw [hC]
          exact hrNe
        have hpr : prog (.pr f) =
            ifEmpty .C (if f then Lab.clU else Lab.no)
              (Lab.prRd f) := rfl
        obtain ⟨v1, h1⟩ := empty_run hpr v St
        have hcond : (if St .C = [] then
            (if f then Lab.clU else Lab.no)
            else (Lab.prRd f)) = (Lab.prRd f) := by
          simp [hCne]
        rw [hcond] at h1
        have hRd : prog (Lab.prRd f) =
            Block.read .C .Rv some id (Lab.prRd f)
              (Lab.prMv f) Lab.no := rfl
        have haC : St .C = delimit q ++ r' := by
          rw [hC, hrEq]
        obtain ⟨v2, S2, h2, hC2, hRv2, fr2⟩ :=
          read_frame hRd (by decide) q r' v1 St haC hRv
        have hMv : prog (Lab.prMv f) =
            moveB .Rv .Pf some id (Lab.prMv f)
              (Lab.fstRd f) := rfl
        obtain ⟨v3, S3, h3, hRv3, hPf3, fr3⟩ :=
          move_run hMv (by decide) v2 S2
        have hPf2 : S2 .Pf = [] := by
          rw [fr2 .Pf (by decide) (by decide), hPf]
        have hPf3' : S3 .Pf = q := by
          rw [hPf3, hRv2, List.reverse_reverse, hPf2,
            List.append_nil]
        have hlenRv2 : (S2 .Rv).length = q.length := by
          rw [hRv2, List.length_reverse]
        rw [hlenRv2] at h3
        cases hqU : undelimit q with
        | none =>
          have hFst : prog (Lab.fstRd f) =
              Block.read .Pf .Fr some id (Lab.fstRd f)
                (Lab.fstNrm f) Lab.no := rfl
          have hUndPf : undelimit (S3 .Pf) = none := by
            rw [hPf3']
            exact hqU
          obtain ⟨v4, S4, h4⟩ :=
            read_bad hFst (by decide) v3 S3 hUndPf
          have hlenPf3 : (S3 .Pf).length = q.length := by
            rw [hPf3']
          rw [hlenPf3] at h4
          have hprNone : pairsRaw u w r = none := by
            rw [hrEq, pairsRaw_delimit, hqU]
          have hmatch : (match pairsRaw u w r with
              | some b => if f || b then Lab.con
                else Lab.no
              | none => Lab.no) = Lab.no := by
            simp [hprNone]
          rw [hmatch]
          have h12 : RunLe prog (1 + (q.length + 1))
              ⟨some (.pr f), v, St⟩
              ⟨some (Lab.prMv f), v2, S2⟩ :=
            RunLe.trans (h1.le le_rfl) (h2.le le_rfl)
          have h123 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1)) ⟨some (.pr f), v, St⟩
              ⟨some (Lab.fstRd f), v3, S3⟩ :=
            RunLe.trans h12 (h3.le le_rfl)
          have h1234 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (q.length + 1))
              ⟨some (.pr f), v, St⟩
              ⟨some Lab.no, v4, S4⟩ :=
            RunLe.trans h123 h4
          refine ⟨v4, S4, h1234.mono (by omega), ?_⟩
          intro b hb hf
          rw [hprNone] at hb
          simp at hb
        | some pq =>
          obtain ⟨p0, q0⟩ := pq
          have hqEq : q = delimit p0 ++ q0 :=
            (Cslib.CookLevin.undelimit_eq_some_iff q
              p0 q0).mp hqU
          have hlenD0 : (delimit p0).length =
              2 * p0.length + 1 := length_delimit p0
          have hqLen : q.length = (delimit p0).length +
              q0.length := by
            rw [hqEq, List.length_append]
          have hFst : prog (Lab.fstRd f) =
              Block.read .Pf .Fr some id (Lab.fstRd f)
                (Lab.fstNrm f) Lab.no := rfl
          have haPf : S3 .Pf = delimit p0 ++ q0 := by
            rw [hPf3', hqEq]
          have hFr3 : S3 .Fr = [] := by
            rw [fr3 .Fr (by decide) (by decide),
              fr2 .Fr (by decide) (by decide), hFr]
          obtain ⟨v4, S4, h4, hPf4, hFr4, fr4⟩ :=
            read_frame hFst (by decide) p0 q0 v3 S3
              haPf hFr3
          have hN1 : prog (Lab.fstNrm f) =
              nrmS .Fr (Lab.sndMv f) := rfl
          obtain ⟨v5, S5, h5, hFr5, fr5⟩ :=
            nrm_run hN1 p0 v4 S4 hFr4
          have hMv2 : prog (Lab.sndMv f) =
              moveB .Pf .Qr some id (Lab.sndMv f)
                (Lab.sndNrm f) := rfl
          obtain ⟨v6, S6, h6, hPf6, hQr6, fr6⟩ :=
            move_run hMv2 (by decide) v5 S5
          have hPf5 : S5 .Pf = q0 := by
            rw [fr5 .Pf (by decide), hPf4]
          have hQr5 : S5 .Qr = [] := by
            rw [fr5 .Qr (by decide),
              fr4 .Qr (by decide) (by decide),
              fr3 .Qr (by decide) (by decide),
              fr2 .Qr (by decide) (by decide), hQr]
          have hQr6' : S6 .Qr = q0.reverse := by
            rw [hQr6, hPf5, hQr5, List.append_nil]
          have hlenPf5 : (S5 .Pf).length =
              q0.length := by
            rw [hPf5]
          rw [hlenPf5] at h6
          have hN2 : prog (Lab.sndNrm f) =
              nrmS .Qr (Lab.cmpU f) := rfl
          obtain ⟨v7, S7, h7, hQr7, fr7⟩ :=
            nrm_run hN2 q0 v6 S6 hQr6'
          have hU7 : S7 .U = rc u := by
            rw [fr7 .U (by decide),
              fr6 .U (by decide) (by decide),
              fr5 .U (by decide),
              fr4 .U (by decide) (by decide),
              fr3 .U (by decide) (by decide),
              fr2 .U (by decide) (by decide), hU]
          have hV7 : S7 .V = rc w := by
            rw [fr7 .V (by decide),
              fr6 .V (by decide) (by decide),
              fr5 .V (by decide),
              fr4 .V (by decide) (by decide),
              fr3 .V (by decide) (by decide),
              fr2 .V (by decide) (by decide), hV]
          have hFr7 : S7 .Fr = rc (decodeNat p0) := by
            rw [fr7 .Fr (by decide),
              fr6 .Fr (by decide) (by decide), hFr5]
          have hS17 : S7 .S1 = [] := by
            rw [fr7 .S1 (by decide),
              fr6 .S1 (by decide) (by decide),
              fr5 .S1 (by decide),
              fr4 .S1 (by decide) (by decide),
              fr3 .S1 (by decide) (by decide),
              fr2 .S1 (by decide) (by decide), hS1]
          have hS27 : S7 .S2 = [] := by
            rw [fr7 .S2 (by decide),
              fr6 .S2 (by decide) (by decide),
              fr5 .S2 (by decide),
              fr4 .S2 (by decide) (by decide),
              fr3 .S2 (by decide) (by decide),
              fr2 .S2 (by decide) (by decide), hS2]
          obtain ⟨v8, S8, h8, hU8, hV8, hFr8, hQr8,
            hS18, hS28, fr8⟩ :=
            cmpPair_run f u w (decodeNat p0)
              (decodeNat q0) v7 S7 hU7 hV7 hFr7 hQr7
              hS17 hS27
          have hC7 : S7 .C = r' := by
            rw [fr7 .C (by decide),
              fr6 .C (by decide) (by decide),
              fr5 .C (by decide),
              fr4 .C (by decide) (by decide),
              fr3 .C (by decide) (by decide), hC2]
          have hC8 : S8 .C = r' := by
            rw [fr8 .C (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide), hC7]
          have hRv7 : S7 .Rv = [] := by
            rw [fr7 .Rv (by decide),
              fr6 .Rv (by decide) (by decide),
              fr5 .Rv (by decide),
              fr4 .Rv (by decide) (by decide), hRv3]
          have hRv8 : S8 .Rv = [] := by
            rw [fr8 .Rv (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide), hRv7]
          have hPf7 : S7 .Pf = [] := by
            rw [fr7 .Pf (by decide), hPf6]
          have hPf8 : S8 .Pf = [] := by
            rw [fr8 .Pf (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide), hPf7]
          have hr'ltN : r'.length < n := by omega
          obtain ⟨v9, S9, h9, hpost9⟩ :=
            ih r.length hlt (f || decide (decodeNat p0
              = u ∧ decodeNat q0 = w)) r' v8 S8 hC8
              hU8 hV8 hRv8 hPf8 hFr8 hQr8 hS18 hS28
              hr'lt
          have hrc1 : (rc (decodeNat p0)).length ≤
              p0.length + 1 :=
            cv_rc_decodeNat_length_le p0
          have hrc2 : (rc (decodeNat q0)).length ≤
              q0.length + 1 :=
            cv_rc_decodeNat_length_le q0
          have h12 : RunLe prog (1 + (q.length + 1))
              ⟨some (.pr f), v, St⟩
              ⟨some (Lab.prMv f), v2, S2⟩ :=
            RunLe.trans (h1.le le_rfl) (h2.le le_rfl)
          have h123 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1)) ⟨some (.pr f), v, St⟩
              ⟨some (Lab.fstRd f), v3, S3⟩ :=
            RunLe.trans h12 (h3.le le_rfl)
          have h1234 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1))
              ⟨some (.pr f), v, St⟩
              ⟨some (Lab.fstNrm f), v4, S4⟩ :=
            RunLe.trans h123 (h4.le le_rfl)
          have h12345 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1) + 1)
              ⟨some (.pr f), v, St⟩
              ⟨some (Lab.sndMv f), v5, S5⟩ :=
            RunLe.trans h1234 (h5.le le_rfl)
          have h123456 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1) + 1 +
              (q0.length + 1)) ⟨some (.pr f), v, St⟩
              ⟨some (Lab.sndNrm f), v6, S6⟩ :=
            RunLe.trans h12345 (h6.le le_rfl)
          have h1234567 : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1) + 1 +
              (q0.length + 1) + 1) ⟨some (.pr f), v, St⟩
              ⟨some (Lab.cmpU f), v7, S7⟩ :=
            RunLe.trans h123456 (h7.le le_rfl)
          have hpre : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1) + 1 +
              (q0.length + 1) + 1 +
              (3 * (rc (decodeNat p0)).length +
              3 * (rc (decodeNat q0)).length + 8))
              ⟨some (.pr f), v, St⟩
              ⟨some (Lab.pr (f || decide (decodeNat p0
              = u ∧ decodeNat q0 = w))), v8, S8⟩ :=
            RunLe.trans h1234567 h8
          have hprDel : pairsRaw u w r =
              (pairsRaw u w r').map (decide (decodeNat p0
              = u ∧ decodeNat q0 = w) || ·) := by
            rw [hrEq, pairsRaw_delimit, hqU]
          have hlabEq : (match pairsRaw u w r with
              | some b => if f || b then Lab.con
                else Lab.no
              | none => Lab.no) =
              (match pairsRaw u w r' with
              | some b' => if (f || decide (decodeNat p0
                = u ∧ decodeNat q0 = w)) || b' then Lab.con
                else Lab.no
              | none => Lab.no) := by
            rw [hprDel]
            cases h : pairsRaw u w r' with
            | none =>
              simp
            | some b' =>
              simp only [Option.map_some]
              by_cases hd : decodeNat p0 = u ∧
                decodeNat q0 = w
              · have hdT : decide (decodeNat p0 = u ∧
                    decodeNat q0 = w) = true :=
                  decide_eq_true hd
                rw [hdT]
                cases f <;> cases b' <;> rfl
              · have hdF : decide (decodeNat p0 = u ∧
                    decodeNat q0 = w) = false :=
                  decide_eq_false hd
                rw [hdF]
                cases f <;> cases b' <;> rfl
          rw [hlabEq]
          have hfull : RunLe prog (1 + (q.length + 1) +
              (q.length + 1) + (p0.length + 1) + 1 +
              (q0.length + 1) + 1 +
              (3 * (rc (decodeNat p0)).length +
              3 * (rc (decodeNat q0)).length + 8) +
              (16 * (r'.length + 1) + (rc u).length +
              (rc w).length)) ⟨some (.pr f), v, St⟩
              ⟨some (match pairsRaw u w r' with
              | some b' => if (f || decide (decodeNat p0
                = u ∧ decodeNat q0 = w)) || b' then Lab.con
                else Lab.no
              | none => Lab.no), v9, S9⟩ :=
            RunLe.trans hpre h9
          refine ⟨v9, S9, hfull.mono (by omega), ?_⟩
          intro b hb hf
          rw [hprDel] at hb
          cases h' : pairsRaw u w r' with
          | none =>
            simp [h'] at hb
          | some b' =>
            simp only [h', Option.map_some] at hb
            have hbEq : (decide (decodeNat p0 = u ∧
                decodeNat q0 = w) || b') = b :=
              Option.some_inj.mp hb
            have hf' : ((f || decide (decodeNat p0 = u ∧
                decodeNat q0 = w)) || b') = true := by
              rw [← hbEq] at hf
              have hass : ∀ a d e : Bool,
                  (a || (d || e)) = ((a || d) || e) := by
                intro a d e
                cases a <;> cases d <;> cases e <;> rfl
              rw [hass] at hf
              exact hf
            obtain ⟨hC9, hU9, hV9, hfr9⟩ :=
              hpost9 b' h' hf'
            refine ⟨hC9, hU9, hV9, ?_⟩
            intro k hkC hkU hkV hkJ
            have hS8k : S8 k = St k := by
              by_cases hkRv : k = .Rv
              · subst hkRv
                rw [hRv8, hRv]
              · by_cases hkPf : k = .Pf
                · subst hkPf
                  rw [hPf8, hPf]
                · by_cases hkFr : k = .Fr
                  · subst hkFr
                    rw [hFr8, hFr]
                  · by_cases hkQr : k = .Qr
                    · subst hkQr
                      rw [hQr8, hQr]
                    · by_cases hkS1 : k = .S1
                      · subst hkS1
                        rw [hS18, hS1]
                      · by_cases hkS2 : k = .S2
                        · subst hkS2
                          rw [hS28, hS2]
                        · rw [fr8 k hkU hkV hkFr hkQr
                            hkS1 hkS2 hkJ,
                          fr7 k hkQr,
                          fr6 k hkPf hkQr,
                          fr5 k hkFr,
                          fr4 k hkPf hkFr,
                          fr3 k hkRv hkPf,
                          fr2 k hkC hkRv]
            rw [hfr9 k hkC hkU hkV hkJ, hS8k]
      | none =>
        by_cases hr0 : r = []
        · have hC0 : St .C = [] := by rw [hC, hr0]
          have hrLen : r.length = 0 := by simp [hr0]
          have hpr : prog (.pr f) =
              ifEmpty .C (if f then Lab.clU else Lab.no)
                (Lab.prRd f) := rfl
          obtain ⟨v1, h1⟩ := empty_run hpr v St
          have hcond : (if St .C = [] then
              (if f then Lab.clU else Lab.no)
              else (Lab.prRd f)) =
              (if f then Lab.clU else Lab.no) := by
            simp [hC0]
          rw [hcond] at h1
          cases f with
          | false =>
            have hprw : pairsRaw u w r = some false := by
              rw [hr0]
              exact pairsRaw_nil u w
            have hmatch : (match pairsRaw u w r with
                | some b => if false || b then Lab.con
                  else Lab.no
                | none => Lab.no) = Lab.no := by
              rw [hprw]
              simp
            rw [hmatch]
            simp at h1
            refine ⟨v1, St, (h1.le le_rfl).mono
              (by omega), ?_⟩
            intro b hb hf
            rw [hprw] at hb
            have hb2 : (false : Bool) = b :=
              Option.some_inj.mp hb
            subst hb2
            simp at hf
          | true =>
            have hprw : pairsRaw u w r = some false := by
              rw [hr0]
              exact pairsRaw_nil u w
            have hmatch : (match pairsRaw u w r with
                | some b => if true || b then Lab.con
                  else Lab.no
                | none => Lab.no) = Lab.con := by
              rw [hprw]
              simp
            rw [hmatch]
            simp at h1
            obtain ⟨v2, S2, h2, hU2, hJ2, fr2⟩ :=
              move_run (l := .clU) (next := .clV)
                (a := .U) (b := .Junk) rfl
                (by decide) v1 St
            have hV2 : S2 .V = rc w := by
              rw [fr2 .V (by decide) (by decide), hV]
            have hC2 : S2 .C = [] := by
              rw [fr2 .C (by decide) (by decide), hC0]
            have hlenU : (St .U).length =
                (rc u).length := by
              rw [hU]
            rw [hlenU] at h2
            obtain ⟨v3, S3, h3, hV3, hJ3, fr3⟩ :=
              move_run (l := .clV) (next := .con)
                (a := .V) (b := .Junk) rfl
                (by decide) v2 S2
            have hlenV : (S2 .V).length =
                (rc w).length := by
              rw [hV2]
            rw [hlenV] at h3
            have h12 : RunLe prog
                (1 + ((rc u).length + 1))
                ⟨some (.pr true), v, St⟩
                ⟨some .clV, v2, S2⟩ :=
              RunLe.trans (h1.le le_rfl)
                (h2.le le_rfl)
            have h123 : RunLe prog (1 +
                ((rc u).length + 1) +
                ((rc w).length + 1))
                ⟨some (.pr true), v, St⟩
                ⟨some .con, v3, S3⟩ :=
              RunLe.trans h12 (h3.le le_rfl)
            refine ⟨v3, S3, h123.mono
              (by omega), ?_⟩
            intro b hb hf
            have hU3 : S3 .U = [] := by
              rw [fr3 .U (by decide) (by decide), hU2]
            have hC3 : S3 .C = [] := by
              rw [fr3 .C (by decide) (by decide), hC2]
            refine ⟨hC3, hU3, hV3, ?_⟩
            intro k hkC hkU hkV hkJ
            rw [fr3 k hkV hkJ, fr2 k hkU hkJ]
        · have hCne : St .C ≠ [] := by rw [hC]; exact hr0
          have hpr : prog (.pr f) =
              ifEmpty .C (if f then Lab.clU else Lab.no)
                (Lab.prRd f) := rfl
          obtain ⟨v1, h1⟩ := empty_run hpr v St
          have hcond : (if St .C = [] then
              (if f then Lab.clU else Lab.no)
              else (Lab.prRd f)) = (Lab.prRd f) := by
            simp [hCne]
          rw [hcond] at h1
          have hbad : prog (Lab.prRd f) =
              Block.read .C .Rv some id (Lab.prRd f)
                (Lab.prMv f) Lab.no := rfl
          have hUnd : undelimit (St .C) = none := by
            rw [hC]
            exact hrU
          obtain ⟨v2, S2, h2⟩ :=
            read_bad hbad (by decide) v1 St hUnd
          have hprNone : pairsRaw u w r = none :=
            pairsRaw_of_undelimit_none hr0 hrU
          have hmatch : (match pairsRaw u w r with
              | some b => if f || b then Lab.con
                else Lab.no
              | none => Lab.no) = Lab.no := by
            simp [hprNone]
          rw [hmatch]
          have hlen : (St .C).length = r.length := by
            rw [hC]
          rw [hlen] at h2
          have h12 : RunLe prog (1 + (r.length + 1))
              ⟨some (.pr f), v, St⟩
              ⟨some Lab.no, v2, S2⟩ :=
            RunLe.trans (h1.le le_rfl) h2
          refine ⟨v2, S2, h12.mono (by omega), ?_⟩
          intro b hb hf
          rw [hprNone] at hb
          simp at hb
  exact aux (r.length + 1) f r v St hC hU hV hRv hPf hFr
    hQr hS1 hS2 (by omega)

private theorem cv_l5b_rc_len (v : ℕ) :
    (rc v).length = (encodeNat v).length := by
  simp [rc]

private theorem cv_l5b_rc_rev (v : ℕ) : (rc v).reverse = encodeNat v := by
  simp [rc]

private theorem cv_l5b_tbl_take_drop (a : List ℕ) (m : ℕ) :
    tbl (a.take m) ++ tbl (a.drop m) = tbl a := by
  induction a generalizing m with
  | nil =>
    simp only [List.take_nil, List.drop_nil, tbl, List.flatMap_nil,
      List.append_nil]
  | cons v vs ih =>
    cases m with
    | zero =>
      simp only [List.take_zero, List.drop_zero]
      rfl
    | succ k =>
      have h := ih k
      simp only [List.take_succ_cons, List.drop_succ_cons, tbl,
        List.flatMap_cons, List.append_assoc] at h ⊢
      rw [h]

private theorem cv_l5b_len_tbl (a : List ℕ) : a.length ≤ (tbl a).length := by
  induction a with
  | nil => simp [tbl]
  | cons v vs ih =>
    have hlen := length_delimit (rc v)
    have happ : (tbl (v :: vs)).length =
        (delimit (rc v)).length + (tbl vs).length := by
      simp [tbl]
    have hlc : (v :: vs).length = vs.length + 1 := by simp
    rw [hlc]
    omega

private theorem cv_l5b_rc_getD_le (a : List ℕ) (j : ℕ) (hj : j < a.length) :
    (rc (a.getD j 0)).length ≤ (tbl a).length := by
  induction a generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    cases j with
    | zero =>
      have hg : (v :: vs).getD 0 0 = v := by simp
      have hlen := length_delimit (rc v)
      have happ : (tbl (v :: vs)).length =
          (delimit (rc v)).length + (tbl vs).length := by
        simp [tbl]
      rw [hg]
      omega
    | succ k =>
      have hg : (v :: vs).getD (k + 1) 0 = vs.getD k 0 := by simp
      have happ : (tbl (v :: vs)).length =
          (delimit (rc v)).length + (tbl vs).length := by
        simp [tbl]
      have hlen : (v :: vs).length = vs.length + 1 := by simp
      rw [hlen] at hj
      have hk : k < vs.length := by omega
      have hih := ih k hk
      rw [hg]
      omega

private theorem cv_l5b_conEmpty (v : Bool) (St : ∀ _ : K, List Bool)
    (hX : St .X = []) :
    ∃ v' S', RunLe prog 1 ⟨some .con, v, St⟩ ⟨some .yes, v', S'⟩ := by
  obtain ⟨v1, r1⟩ :=
    empty_run (l := .con) (l₀ := .yes) (l₁ := .conRd) (k := .X) rfl v St
  rw [ite_eq_left hX] at r1
  exact ⟨v1, St, Run.le r1 le_rfl⟩

private theorem cv_l5b_conStep (r : List Bool) (v : Bool) (St : ∀ _ : K, List Bool)
    (hX : St .X = r) (hr : r ≠ []) :
    ∃ v', Run prog 1 ⟨some .con, v, St⟩ ⟨some .conRd, v', St⟩ := by
  obtain ⟨v1, r1⟩ :=
    empty_run (l := .con) (l₀ := .yes) (l₁ := .conRd) (k := .X) rfl v St
  have hne : ¬St .X = [] := by
    rw [hX]
    exact hr
  rw [ite_eq_right hne] at r1
  exact ⟨v1, r1⟩

private theorem cv_l5b_ixLoad (a : List ℕ) (e : Bool) (s rest : List Bool)
    (v : Bool) (St : ∀ _ : K, List Bool) (hC : St .C = delimit s ++ rest)
    (hA : St .A = tbl a) (hT : St .T = []) (hJr : St .Jr = []) (hJ : St .J = [])
    (hD : St .D = []) (hS3 : St .S3 = []) (hS4 : St .S4 = [])
    (hreg : St (reg e) = []) :
    ∃ v' S',
      RunLe prog
        ((s.length + 1) + 1 + ((encodeNat (decodeNat s)).length + 1) +
          ((a.length + 1) *
            (2 * (encodeNat (decodeNat s)).length + 3 * (tbl a).length + 8)) +
          ((tbl a).length + 1))
        ⟨some (.ixRd e), v, St⟩
        ⟨some (if decodeNat s < a.length then (if e then .pr false else .ixRd true)
          else .no), v', S'⟩ ∧
      (decodeNat s < a.length →
        S' .C = rest ∧ S' .A = tbl a ∧ S' .T = [] ∧
          S' (reg e) = rc (a.getD (decodeNat s) 0) ∧
          S' .Jr = [] ∧ S' .J = [] ∧ S' .D = [] ∧ S' .S3 = [] ∧ S' .S4 = [] ∧
          ∀ k, k ≠ .C → k ≠ .Jr → k ≠ .J → k ≠ .A → k ≠ .T → k ≠ reg e →
            k ≠ .D → k ≠ .S3 → k ≠ .S4 → k ≠ .Junk → S' k = St k) := by
  obtain ⟨v1, S1, r1, hC1, hJr1, fr1⟩ :=
    read_frame (l := .ixRd e) (good := .ixNrm e) (bad := .no) (a := .C)
      (b := .Jr) rfl (by decide) s rest v St hC hJr
  obtain ⟨v2, S2, r2, hJr2, fr2⟩ :=
    nrm_run (l := .ixNrm e) (next := .ixMv e) (k := .Jr) rfl s v1 S1 hJr1
  obtain ⟨v3, S3, r3, hJr3, hJ3, fr3⟩ :=
    move_run (l := .ixMv e) (next := .lk e) (a := .Jr) (b := .J) rfl
      (by decide) v2 S2
  have hJ2 : S2 .J = [] := by
    rw [fr2 .J (by decide), fr1 .J (by decide) (by decide), hJ]
  have hJ3' : S3 .J = encodeNat (decodeNat s) := by
    rw [hJ3, hJr2, cv_l5b_rc_rev, hJ2, List.append_nil]
  have hr3len : (S2 .Jr).length = (encodeNat (decodeNat s)).length := by
    rw [hJr2, cv_l5b_rc_len]
  have hA3 : S3 .A = tbl a := by
    rw [fr3 .A (by decide) (by decide), fr2 .A (by decide),
      fr1 .A (by decide) (by decide), hA]
  have hT3 : S3 .T = (tbl ([] : List ℕ)).reverse := by
    have h : S3 .T = [] := by
      rw [fr3 .T (by decide) (by decide), fr2 .T (by decide),
        fr1 .T (by decide) (by decide), hT]
    rw [h]
    rfl
  have hreg3 : S3 (reg e) = [] := by
    rw [fr3 (reg e) (by cases e <;> decide) (by cases e <;> decide),
      fr2 (reg e) (by cases e <;> decide),
      fr1 (reg e) (by cases e <;> decide) (by cases e <;> decide), hreg]
  have hD3 : S3 .D = [] := by
    rw [fr3 .D (by decide) (by decide), fr2 .D (by decide),
      fr1 .D (by decide) (by decide), hD]
  have hS33 : S3 .S3 = [] := by
    rw [fr3 .S3 (by decide) (by decide), fr2 .S3 (by decide),
      fr1 .S3 (by decide) (by decide), hS3]
  have hS43 : S3 .S4 = [] := by
    rw [fr3 .S4 (by decide) (by decide), fr2 .S4 (by decide),
      fr1 .S4 (by decide) (by decide), hS4]
  obtain ⟨v4, S4, r4, hw⟩ :=
    walk_run e a [] (decodeNat s) v3 S3 hJ3' hA3 hT3 hreg3 hD3 hS33 hS43
  have hpre : ([] : List ℕ) ++ a = a := rfl
  rw [hpre] at r4
  have r3' : Run prog ((encodeNat (decodeNat s)).length + 1)
      ⟨some (.ixMv e), v2, S2⟩ ⟨some (.lk e), v3, S3⟩ :=
    Run.of_eq r3 (by rw [hr3len])
  by_cases hj : decodeNat s < a.length
  · rw [ite_eq_left hj]
    rw [ite_eq_left hj] at r4
    obtain ⟨hA4, hT4, hreg4, hJ4, hD4, hS34, hS44, fr4⟩ := hw hj
    have hpre2 : ([] : List ℕ) ++ a.take (decodeNat s + 1) =
        a.take (decodeNat s + 1) := rfl
    rw [hpre2] at hT4
    obtain ⟨v5, S5, r5, hT5, hA5, fr5⟩ :=
      move_run (l := .tblRs e) (next := if e then .pr false else .ixRd true)
        (a := .T) (b := .A) rfl (by decide) v4 S4
    have hA5' : S5 .A = tbl a := by
      rw [hA5, hT4, List.reverse_reverse, hA4, cv_l5b_tbl_take_drop]
    have hr5len : (S4 .T).length =
        (tbl (a.take (decodeNat s + 1))).length := by
      rw [hT4, List.length_reverse]
    have htake : (tbl (a.take (decodeNat s + 1))).length ≤ (tbl a).length := by
      have htd := cv_l5b_tbl_take_drop a (decodeNat s + 1)
      have hlen : (tbl a).length = (tbl (a.take (decodeNat s + 1))).length +
          (tbl (a.drop (decodeNat s + 1))).length := by
        rw [← htd, List.length_append]
      omega
    have hC5 : S5 .C = rest := by
      rw [fr5 .C (by decide) (by decide),
        fr4 .C (by decide) (by decide) (by decide) (by cases e <;> decide)
          (by decide),
        fr3 .C (by decide) (by decide), fr2 .C (by decide), hC1]
    have hreg5 : S5 (reg e) = rc (a.getD (decodeNat s) 0) := by
      rw [fr5 (reg e) (by cases e <;> decide) (by cases e <;> decide), hreg4]
    have hJr5 : S5 .Jr = [] := by
      rw [fr5 .Jr (by decide) (by decide),
        fr4 .Jr (by decide) (by decide) (by decide) (by cases e <;> decide)
          (by decide),
        hJr3]
    have hJ5 : S5 .J = [] := by
      rw [fr5 .J (by decide) (by decide), hJ4]
    have hD5 : S5 .D = [] := by
      rw [fr5 .D (by decide) (by decide), hD4]
    have hS35 : S5 .S3 = [] := by
      rw [fr5 .S3 (by decide) (by decide), hS34]
    have hS45 : S5 .S4 = [] := by
      rw [fr5 .S4 (by decide) (by decide), hS44]
    have fr5full : ∀ k, k ≠ .C → k ≠ .Jr → k ≠ .J → k ≠ .A → k ≠ .T →
        k ≠ reg e → k ≠ .D → k ≠ .S3 → k ≠ .S4 → k ≠ .Junk → S5 k = St k := by
      intro k hCk hJrk hJk hAk hTk hregk hDk hS3k hS4k hJunkk
      rw [fr5 k hTk hAk, fr4 k hJk hAk hTk hregk hJunkk, fr3 k hJrk hJk,
        fr2 k hJrk, fr1 k hCk hJrk]
    have rall :=
      RunLe.trans
        (RunLe.trans (RunLe.trans (Run.le r1 le_rfl) (Run.le r2 le_rfl))
          (RunLe.trans (Run.le r3' le_rfl) r4))
        (Run.le r5 le_rfl)
    refine ⟨v5, S5, RunLe.mono rall ?_, fun _ => ⟨hC5, hA5', hT5, hreg5, hJr5,
      hJ5, hD5, hS35, hS45, fr5full⟩⟩
    nlinarith [hr5len, htake]
  · rw [ite_eq_right hj]
    rw [ite_eq_right hj] at r4
    have rall0 :=
      RunLe.trans (RunLe.trans (Run.le r1 le_rfl) (Run.le r2 le_rfl))
        (RunLe.trans (Run.le r3' le_rfl) r4)
    refine ⟨v4, S4, RunLe.mono rall0 ?_, fun h => absurd h hj⟩
    nlinarith [Nat.zero_le ((tbl a).length)]

private theorem cv_l5c_bnd_e4 (M Q Rs L S E A T : ℕ) (hM2 : 1 ≤ M ^ 2)
    (hMM : M ≤ M ^ 2) (hL : L = 2 * Q + 1 + Rs) (hE : E ≤ S + 1)
    (hSQ : S ≤ Q) (hQ1 : 1 ≤ Q) (hAM : A + 1 ≤ M) (hTM : T ≤ M) :
    (1 + (Q + 1) + (Q + 1)) + ((S + 1) + 1 + (E + 1) + (A + 1) *
      (2 * E + 3 * T + 8) + (T + 1)) ≤ 16 * (L + 1) * M ^ 2 := by
  nlinarith only [hM2, hMM, hL, hE, hSQ, hQ1, hAM, hTM, Nat.zero_le M,
    Nat.zero_le (M ^ 2), Nat.zero_le Q, Nat.zero_le E, Nat.zero_le T]

/-- **The constraint phase.** From `con` with $X$ holding a raw constraint list $r$, $A$ the
table of the values $a$, and the work stacks of the phase empty, the machine reaches, within
$16(|r| + 1)(|\mathrm{tbl}(a)| + |a| + 1)^2$ steps, `yes` if `conCheck a r` and `no` otherwise.
-/
theorem cons_run (a : List ℕ) : ∀ (r : List Bool) (v : Bool) (St : ∀ _ : K, List Bool),
    St .X = r → St .A = tbl a → St .Rv = [] → St .C = [] → St .Jr = [] → St .J = [] →
    St .D = [] → St .S3 = [] → St .S4 = [] → St .T = [] → St .U = [] → St .V = [] →
    St .Pf = [] → St .Fr = [] → St .Qr = [] → St .S1 = [] → St .S2 = [] →
    ∃ v' S', RunLe prog (16 * (r.length + 1) * ((tbl a).length + a.length + 1) ^ 2)
      ⟨some .con, v, St⟩ ⟨some (if conCheck a r then .yes else .no), v', S'⟩ := by
  set M := (tbl a).length + a.length + 1 with hMdef
  have hM1 : 1 ≤ M := by omega
  have hM2 : 1 ≤ M ^ 2 := by nlinarith only [hM1, Nat.zero_le M]
  have hMM : M ≤ M ^ 2 := by nlinarith only [hM1, Nat.zero_le M]
  have hAM : a.length + 1 ≤ M := by omega
  have hTM : (tbl a).length ≤ M := by omega
  have hAT : a.length ≤ (tbl a).length := cv_l5b_len_tbl a
  suffices hall : ∀ (m : ℕ) (r : List Bool), r.length ≤ m → ∀ (v : Bool)
      (St : ∀ _ : K, List Bool), St .X = r → St .A = tbl a → St .Rv = [] →
      St .C = [] → St .Jr = [] → St .J = [] → St .D = [] → St .S3 = [] →
      St .S4 = [] → St .T = [] → St .U = [] → St .V = [] → St .Pf = [] →
      St .Fr = [] → St .Qr = [] → St .S1 = [] → St .S2 = [] → ∃ v' S',
      RunLe prog (16 * (r.length + 1) * M ^ 2) ⟨some .con, v, St⟩
        ⟨some (if conCheck a r then .yes else .no), v', S'⟩ by
    intro r v St hX hA hRv hC hJr hJ hD hS3 hS4 hT hU hV hPf hFr hQr hS1 hS2
    exact hall r.length r le_rfl v St hX hA hRv hC hJr hJ hD hS3 hS4 hT hU hV
      hPf hFr hQr hS1 hS2
  intro m
  induction m with
  | zero =>
    intro r hr v St hX hA hRv hC hJr hJ hD hS3 hS4 hT hU hV hPf hFr hQr hS1 hS2
    cases r with
    | nil =>
      have hcc : conCheck a [] = true := conCheck_nil a
      obtain ⟨v1, S1, r1⟩ := cv_l5b_conEmpty v St hX
      rw [hcc]
      refine ⟨v1, S1, RunLe.mono r1 ?_⟩
      nlinarith only [hM2, Nat.zero_le (([] : List Bool).length),
        Nat.zero_le (16 * (([] : List Bool).length + 1))]
    | cons hd tl =>
      simp only [List.length_cons] at hr
      omega
  | succ m ih =>
    intro r hr v St hX hA hRv hC hJr hJ hD hS3 hS4 hT hU hV hPf hFr hQr hS1 hS2
    cases r with
    | nil =>
      have hcc : conCheck a [] = true := conCheck_nil a
      obtain ⟨v1, S1, r1⟩ := cv_l5b_conEmpty v St hX
      rw [hcc]
      refine ⟨v1, S1, RunLe.mono r1 ?_⟩
      nlinarith only [hM2, Nat.zero_le (([] : List Bool).length),
        Nat.zero_le (16 * (([] : List Bool).length + 1))]
    | cons hd tl =>
      have hr0 : hd :: tl ≠ [] := by simp
      obtain ⟨v1, r1⟩ := cv_l5b_conStep (hd :: tl) v St hX hr0
      cases hur : undelimit (hd :: tl) with
      | none =>
        obtain ⟨v2, S2, r2⟩ :=
          read_bad (l := .conRd) (good := .conMv) (bad := .no) (a := .X)
            (b := .Rv) rfl (by decide) v1 St (by rw [hX]; exact hur)
        rw [hX] at r2
        have hcc : conCheck a (hd :: tl) = false :=
          conCheck_of_undelimit_none hr0 hur
        rw [hcc]
        refine ⟨v2, S2, RunLe.mono (RunLe.trans (Run.le r1 le_rfl) r2) ?_⟩
        nlinarith only [hM2, Nat.zero_le (hd :: tl).length,
          Nat.zero_le (16 * ((hd :: tl).length + 1))]
      | some pr =>
        obtain ⟨q, rest⟩ := pr
        have hqr : hd :: tl = delimit q ++ rest :=
          (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hur
        have hL : (hd :: tl).length = 2 * q.length + 1 + rest.length := by
          rw [hqr, List.length_append, length_delimit]
        have hXr : St .X = delimit q ++ rest := by rw [hX, hqr]
        have hcon : conCheck a (hd :: tl) =
            (oneCon a q && conCheck a rest) := by
          have h := conCheck_delimit a q rest
          rw [← hqr] at h
          exact h
        obtain ⟨v2, S1, r2, hX1, hRv1, fr1⟩ :=
          read_frame (l := .conRd) (good := .conMv) (bad := .no) (a := .X)
            (b := .Rv) rfl (by decide) q rest v1 St hXr hRv
        have hC1 : S1 .C = [] := by
          rw [fr1 .C (by decide) (by decide), hC]
        obtain ⟨v3, S2, r3, hRv2, hC2raw, fr2⟩ :=
          move_run (l := .conMv) (next := .ixRd false) (a := .Rv) (b := .C)
            rfl (by decide) v2 S1
        have hC2 : S2 .C = q := by
          rw [hC2raw, hRv1, List.reverse_reverse, hC1, List.append_nil]
        have hr3len : (S1 .Rv).length = q.length := by
          rw [hRv1, List.length_reverse]
        have r3' : Run prog (q.length + 1) ⟨some .conMv, v2, S1⟩
            ⟨some (.ixRd false), v3, S2⟩ :=
          Run.of_eq r3 (by rw [hr3len])
        have r123 :=
          RunLe.trans (RunLe.trans (Run.le r1 le_rfl) (Run.le r2 le_rfl))
            (Run.le r3' le_rfl)
        have hA2 : S2 .A = tbl a := by
          rw [fr2 .A (by decide) (by decide), fr1 .A (by decide) (by decide),
            hA]
        have hT2 : S2 .T = [] := by
          rw [fr2 .T (by decide) (by decide), fr1 .T (by decide) (by decide),
            hT]
        have hJr2 : S2 .Jr = [] := by
          rw [fr2 .Jr (by decide) (by decide), fr1 .Jr (by decide) (by decide),
            hJr]
        have hJ2 : S2 .J = [] := by
          rw [fr2 .J (by decide) (by decide), fr1 .J (by decide) (by decide),
            hJ]
        have hD2 : S2 .D = [] := by
          rw [fr2 .D (by decide) (by decide), fr1 .D (by decide) (by decide),
            hD]
        have hS32 : S2 .S3 = [] := by
          rw [fr2 .S3 (by decide) (by decide), fr1 .S3 (by decide) (by decide),
            hS3]
        have hS42 : S2 .S4 = [] := by
          rw [fr2 .S4 (by decide) (by decide), fr1 .S4 (by decide) (by decide),
            hS4]
        have hU2 : S2 .U = [] := by
          rw [fr2 .U (by decide) (by decide), fr1 .U (by decide) (by decide),
            hU]
        have hV2 : S2 .V = [] := by
          rw [fr2 .V (by decide) (by decide), fr1 .V (by decide) (by decide),
            hV]
        cases hur1 : undelimit q with
        | none =>
          obtain ⟨v4, S4, r4⟩ :=
            read_bad (l := .ixRd false) (good := .ixNrm false) (bad := .no)
              (a := .C) (b := .Jr) rfl (by decide) v3 S2
              (by rw [hC2]; exact hur1)
          rw [hC2] at r4
          have hone : oneCon a q = false := oneCon_eq_false (Or.inl hur1)
          have hcc : conCheck a (hd :: tl) = false := by simp [hcon, hone]
          rw [hcc]
          refine ⟨v4, S4, RunLe.mono (RunLe.trans r123 r4) ?_⟩
          nlinarith only [hM2, hL, Nat.zero_le q.length, Nat.zero_le rest.length]
        | some pr1 =>
          obtain ⟨sj, q'⟩ := pr1
          have hq : q = delimit sj ++ q' :=
            (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hur1
          have hQ1 : q.length = 2 * sj.length + 1 + q'.length := by
            rw [hq, List.length_append, length_delimit]
          have hS1Q : sj.length ≤ q.length := by omega
          have hQ'le : q'.length ≤ q.length := by omega
          have hQ1ge : 1 ≤ q.length := by omega
          have hEj : (encodeNat (decodeNat sj)).length ≤ sj.length + 1 := by
            rw [← cv_l5b_rc_len]
            exact cv_rc_decodeNat_length_le sj
          have hC2' : S2 .C = delimit sj ++ q' := by
            rw [hC2]
            exact hq
          have hreg2 : S2 (reg false) = [] := hU2
          obtain ⟨v4, S3, r4, hpost4⟩ :=
            cv_l5b_ixLoad a false sj q' v3 S2 hC2' hA2 hT2 hJr2 hJ2 hD2 hS32
              hS42 hreg2
          by_cases hj : decodeNat sj < a.length
          · rw [ite_eq_left hj] at r4
            obtain ⟨hC3, hA3, hT3, hreg3, hJr3, hJ3, hD3, hS33, hS43, fr3⟩ :=
              hpost4 hj
            have r1234 := RunLe.trans r123 r4
            have hA1 : 1 ≤ a.length := by omega
            cases hur2 : undelimit q' with
            | none =>
              obtain ⟨v5, S5, r5⟩ :=
                read_bad (l := .ixRd true) (good := .ixNrm true) (bad := .no)
                  (a := .C) (b := .Jr) rfl (by decide) v4 S3
                  (by rw [hC3]; exact hur2)
              rw [hC3] at r5
              have hone : oneCon a q = false :=
                oneCon_eq_false (Or.inr ⟨sj, q', hur1, hur2⟩)
              have hcc : conCheck a (hd :: tl) = false := by simp [hcon, hone]
              rw [hcc]
              refine ⟨v5, S5, RunLe.mono (RunLe.trans r1234 r5) ?_⟩
              nlinarith only [hM2, hMM, hL, hEj, hS1Q, hQ'le, hQ1ge, hAM, hTM, hA1,
                Nat.zero_le M, Nat.zero_le (M ^ 2), Nat.zero_le q.length,
                Nat.zero_le (encodeNat (decodeNat sj)).length,
                Nat.zero_le (tbl a).length]
            | some pr2 =>
              obtain ⟨sk, r'⟩ := pr2
              have hq' : q' = delimit sk ++ r' :=
                (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hur2
              have hqq : q = delimit sj ++ (delimit sk ++ r') := by
                rw [hq, hq']
              have hQ : q.length = (2 * sj.length + 1) +
                  ((2 * sk.length + 1) + r'.length) := by
                rw [hqq, List.length_append, length_delimit,
                  List.length_append, length_delimit]
              have hS2Q : sk.length ≤ q.length := by omega
              have hR'Q : r'.length ≤ q.length := by omega
              have hQ2 : 2 ≤ q.length := by omega
              have hEk : (encodeNat (decodeNat sk)).length ≤
                  sk.length + 1 := by
                rw [← cv_l5b_rc_len]
                exact cv_rc_decodeNat_length_le sk
              have hV3 : S3 .V = [] := by
                rw [fr3 .V (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide), hV2]
              have hreg3' : S3 (reg true) = [] := hV3
              have hC3' : S3 .C = delimit sk ++ r' := by
                rw [hC3]
                exact hq'
              obtain ⟨v5, S4, r5, hpost5⟩ :=
                cv_l5b_ixLoad a true sk r' v4 S3 hC3' hA3 hT3 hJr3 hJ3 hD3
                  hS33 hS43 hreg3'
              by_cases hk : decodeNat sk < a.length
              · rw [ite_eq_left hk] at r5
                obtain ⟨hC4, hA4, hT4, hreg4, hJr4, hJ4, hD4, hS34, hS44,
                  fr4⟩ := hpost5 hk
                have r12345 := RunLe.trans r1234 r5
                have hU4 : S4 .U = rc (a.getD (decodeNat sj) 0) := by
                  rw [fr4 .U (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide)]
                  exact hreg3
                have hV4 : S4 .V = rc (a.getD (decodeNat sk) 0) := hreg4
                have hRv4 : S4 .Rv = [] := by
                  rw [fr4 .Rv (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .Rv (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), hRv2]
                have hPf4 : S4 .Pf = [] := by
                  rw [fr4 .Pf (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .Pf (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), fr2 .Pf (by decide) (by decide),
                    fr1 .Pf (by decide) (by decide), hPf]
                have hFr4 : S4 .Fr = [] := by
                  rw [fr4 .Fr (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .Fr (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), fr2 .Fr (by decide) (by decide),
                    fr1 .Fr (by decide) (by decide), hFr]
                have hQr4 : S4 .Qr = [] := by
                  rw [fr4 .Qr (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .Qr (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), fr2 .Qr (by decide) (by decide),
                    fr1 .Qr (by decide) (by decide), hQr]
                have hS14 : S4 .S1 = [] := by
                  rw [fr4 .S1 (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .S1 (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), fr2 .S1 (by decide) (by decide),
                    fr1 .S1 (by decide) (by decide), hS1]
                have hS24 : S4 .S2 = [] := by
                  rw [fr4 .S2 (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide), fr3 .S2 (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide), fr2 .S2 (by decide) (by decide),
                    fr1 .S2 (by decide) (by decide), hS2]
                have hRu : (rc (a.getD (decodeNat sj) 0)).length ≤
                    (tbl a).length :=
                  cv_l5b_rc_getD_le a (decodeNat sj) hj
                have hRw : (rc (a.getD (decodeNat sk) 0)).length ≤
                    (tbl a).length :=
                  cv_l5b_rc_getD_le a (decodeNat sk) hk
                obtain ⟨v6, S5, r6, hpost6⟩ :=
                  pairs_run false (a.getD (decodeNat sj) 0)
                    (a.getD (decodeNat sk) 0) r' v5 S4 hC4 hU4 hV4 hRv4 hPf4
                    hFr4 hQr4 hS14 hS24
                have hone0 := oneCon_delimit a sj sk r'
                rw [← hqq] at hone0
                have hbeq1 : ((none : Option Bool) == some true) = false :=
                  rfl
                have hbeq2 : ((some true : Option Bool) == some true) = true :=
                  rfl
                have hbeq3 : ((some false : Option Bool) == some true) =
                    false := rfl
                have hd1 : decide (decodeNat sj < a.length) = true := by
                  simpa using hj
                have hd2 : decide (decodeNat sk < a.length) = true := by
                  simpa using hk
                cases hpr : pairsRaw (a.getD (decodeNat sj) 0)
                    (a.getD (decodeNat sk) 0) r' with
                | none =>
                  simp only [hpr] at r6
                  simp only [hpr, hbeq1, Bool.and_false] at hone0
                  have hcc : conCheck a (hd :: tl) = false := by
                    simp [hcon, hone0]
                  rw [hcc]
                  refine ⟨v6, S5, RunLe.mono (RunLe.trans r12345 r6) ?_⟩
                  nlinarith only [hM2, hMM, hL, hEj, hEk, hS1Q, hS2Q, hR'Q, hQ2,
                    hAM, hTM, hA1, hRu, hRw, Nat.zero_le M,
                    Nat.zero_le (M ^ 2), Nat.zero_le q.length,
                    Nat.zero_le (encodeNat (decodeNat sj)).length,
                    Nat.zero_le (encodeNat (decodeNat sk)).length,
                    Nat.zero_le (tbl a).length]
                | some b =>
                  cases b with
                  | true =>
                    simp only [hpr] at r6
                    simp only [hpr, hbeq2, hd1, hd2] at hone0
                    have honeT : oneCon a q = true := by simp [hone0]
                    have hccT : conCheck a (hd :: tl) = conCheck a rest := by
                      simp [hcon, honeT]
                    obtain ⟨hC5, hU5, hV5, fr5⟩ := hpost6 true hpr rfl
                    have hX5 : S5 .X = rest := by
                      rw [fr5 .X (by decide) (by decide) (by decide) (by decide),
                        fr4 .X (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr3 .X (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide),
                        fr2 .X (by decide) (by decide), hX1]
                    have hA5 : S5 .A = tbl a := by
                      rw [fr5 .A (by decide) (by decide) (by decide) (by decide),
                        hA4]
                    have hRv5 : S5 .Rv = [] := by
                      rw [fr5 .Rv (by decide) (by decide) (by decide)
                        (by decide), fr4 .Rv (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .Rv
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), hRv2]
                    have hJr5 : S5 .Jr = [] := by
                      rw [fr5 .Jr (by decide) (by decide) (by decide)
                        (by decide), hJr4]
                    have hJ5 : S5 .J = [] := by
                      rw [fr5 .J (by decide) (by decide) (by decide) (by decide),
                        hJ4]
                    have hD5 : S5 .D = [] := by
                      rw [fr5 .D (by decide) (by decide) (by decide) (by decide),
                        hD4]
                    have hS35 : S5 .S3 = [] := by
                      rw [fr5 .S3 (by decide) (by decide) (by decide)
                        (by decide), hS34]
                    have hS45 : S5 .S4 = [] := by
                      rw [fr5 .S4 (by decide) (by decide) (by decide)
                        (by decide), hS44]
                    have hT5 : S5 .T = [] := by
                      rw [fr5 .T (by decide) (by decide) (by decide) (by decide),
                        hT4]
                    have hPf5 : S5 .Pf = [] := by
                      rw [fr5 .Pf (by decide) (by decide) (by decide)
                        (by decide), fr4 .Pf (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .Pf
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr2 .Pf (by decide)
                        (by decide), fr1 .Pf (by decide) (by decide), hPf]
                    have hFr5 : S5 .Fr = [] := by
                      rw [fr5 .Fr (by decide) (by decide) (by decide)
                        (by decide), fr4 .Fr (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .Fr
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr2 .Fr (by decide)
                        (by decide), fr1 .Fr (by decide) (by decide), hFr]
                    have hQr5 : S5 .Qr = [] := by
                      rw [fr5 .Qr (by decide) (by decide) (by decide)
                        (by decide), fr4 .Qr (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .Qr
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr2 .Qr (by decide)
                        (by decide), fr1 .Qr (by decide) (by decide), hQr]
                    have hS15 : S5 .S1 = [] := by
                      rw [fr5 .S1 (by decide) (by decide) (by decide)
                        (by decide), fr4 .S1 (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .S1
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr2 .S1 (by decide)
                        (by decide), fr1 .S1 (by decide) (by decide), hS1]
                    have hS25 : S5 .S2 = [] := by
                      rw [fr5 .S2 (by decide) (by decide) (by decide)
                        (by decide), fr4 .S2 (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide), fr3 .S2
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide), fr2 .S2 (by decide)
                        (by decide), fr1 .S2 (by decide) (by decide), hS2]
                    have hlt : rest.length ≤ m := by omega
                    obtain ⟨v7, S6, r7⟩ :=
                      ih rest hlt v6 S5 hX5 hA5 hRv5 hC5 hJr5 hJ5 hD5 hS35 hS45
                        hT5 hU5 hV5 hPf5 hFr5 hQr5 hS15 hS25
                    rw [← hccT] at r7
                    refine ⟨v7, S6, RunLe.mono
                      (RunLe.trans (RunLe.trans r12345 r6) r7) ?_⟩
                    nlinarith only [hM2, hMM, hL, hEj, hEk, hS1Q, hS2Q, hR'Q, hQ2,
                      hAM, hTM, hA1, hRu, hRw, Nat.zero_le M,
                      Nat.zero_le (M ^ 2), Nat.zero_le q.length,
                      Nat.zero_le (encodeNat (decodeNat sj)).length,
                      Nat.zero_le (encodeNat (decodeNat sk)).length,
                      Nat.zero_le (tbl a).length]
                  | false =>
                    simp only [hpr] at r6
                    simp only [hpr, hbeq3, Bool.and_false] at hone0
                    have hcc : conCheck a (hd :: tl) = false := by
                      simp [hcon, hone0]
                    rw [hcc]
                    refine ⟨v6, S5, RunLe.mono (RunLe.trans r12345 r6) ?_⟩
                    nlinarith only [hM2, hMM, hL, hEj, hEk, hS1Q, hS2Q, hR'Q, hQ2,
                      hAM, hTM, hA1, hRu, hRw, Nat.zero_le M,
                      Nat.zero_le (M ^ 2), Nat.zero_le q.length,
                      Nat.zero_le (encodeNat (decodeNat sj)).length,
                      Nat.zero_le (encodeNat (decodeNat sk)).length,
                      Nat.zero_le (tbl a).length]
              · rw [ite_eq_right hk] at r5
                have hone0 := oneCon_delimit a sj sk r'
                rw [← hqq] at hone0
                have hd2f : decide (decodeNat sk < a.length) = false := by
                  simp [hk]
                simp only [hd2f, Bool.and_false] at hone0
                have hcc : conCheck a (hd :: tl) = false := by
                  simp [hcon, hone0]
                rw [hcc]
                refine ⟨v5, S4, RunLe.mono (RunLe.trans r1234 r5) ?_⟩
                nlinarith only [hM2, hMM, hL, hEj, hEk, hS1Q, hS2Q, hQ2, hAM, hTM,
                  hA1, Nat.zero_le M, Nat.zero_le (M ^ 2), Nat.zero_le q.length,
                  Nat.zero_le (encodeNat (decodeNat sj)).length,
                  Nat.zero_le (encodeNat (decodeNat sk)).length,
                  Nat.zero_le (tbl a).length]
          · rw [ite_eq_right hj] at r4
            have hone : oneCon a q = false := by
              cases hur2 : undelimit q' with
              | none => exact oneCon_eq_false (Or.inr ⟨sj, q', hur1, hur2⟩)
              | some pr2 =>
                obtain ⟨sk, r'⟩ := pr2
                have hq' : q' = delimit sk ++ r' :=
                  (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hur2
                have hqq : q = delimit sj ++ (delimit sk ++ r') := by
                  rw [hq, hq']
                have hone0 := oneCon_delimit a sj sk r'
                rw [← hqq] at hone0
                have hd1f : decide (decodeNat sj < a.length) = false := by
                  simp [hj]
                simp [hone0, hd1f]
            have hcc : conCheck a (hd :: tl) = false := by simp [hcon, hone]
            rw [hcc]
            refine ⟨v4, S3, RunLe.mono (RunLe.trans r123 r4) ?_⟩
            exact cv_l5c_bnd_e4 M q.length rest.length (hd :: tl).length
              sj.length (encodeNat (decodeNat sj)).length a.length (tbl a).length
              hM2 hMM hL hEj hS1Q hQ1ge hAM hTM

private theorem cv_a1_tbl_of_dom {p w : List Bool} {a : List ℕ}
    (h : domCheck p w = some a) :
    (tbl a).length + a.length ≤ 4 * w.length := by
  unfold domCheck at h
  cases hp : bitDecode (α := List (List ℕ)) p with
  | none =>
    simp [hp] at h
  | some ds =>
    cases hw : bitDecode (α := List ℕ) w with
    | none =>
      simp [hp, hw] at h
    | some b =>
      simp only [hp, hw] at h
      split at h
      · rw [h] at hw
        exact tbl_length_le hw
      · cases h

/-- **Correctness and time bound of the verifier machine.** Start the machine at its start label
with $x$ on the input stack $X$, $w$ on the certificate stack $W$ and every other stack empty.
Within $1024(|x| + |w| + 1)^3$ steps it reaches `yes` if the check accepts $(x, w)$ and `no`
otherwise. -/
theorem run (x w : List Bool) (v : Bool) (St : ∀ _ : K, List Bool) (hX : St .X = x)
    (hW : St .W = w) (h0 : ∀ k, k ≠ .X → k ≠ .W → St k = []) :
    ∃ v' S', RunLe prog (1024 * (x.length + w.length + 1) ^ 3) ⟨some start, v, St⟩
      ⟨some (if cspCheck x w then .yes else .no), v', S'⟩ := by
  unfold start
  cases hx : undelimit x with
  | none =>
    have hcspF : cspCheck x w = false := by
      simp [cspCheck_eq x w, hx]
    have hif : (if cspCheck x w then Lab.yes else Lab.no) = Lab.no := by
      simp [hcspF]
    rw [hif]
    have hXnone : undelimit (St .X) = none := by
      rw [hX, hx]
    obtain ⟨v', S', hr⟩ :=
      read_bad (l := .split) (good := .splitMv) (bad := .no)
        (a := .X) (b := .Rv) rfl (by decide) v St hXnone
    have hlen : (St .X).length = x.length := by
      rw [hX]
    refine ⟨v', S', RunLe.mono hr ?_⟩
    rw [hlen]
    nlinarith [Nat.zero_le x.length, Nat.zero_le w.length,
      sq_nonneg (x.length + w.length + 1)]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hxeq : x = delimit p ++ r :=
      (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hx
    have ha : St .X = delimit p ++ r := by
      rw [hX, hxeq]
    have hb : St .Rv = [] :=
      h0 .Rv (by decide) (by decide)
    obtain ⟨v1, S1, r1, hS1X, hS1Rv, fr1⟩ :=
      read_frame (l := .split) (good := .splitMv) (bad := .no)
        (a := .X) (b := .Rv) rfl (by decide) p r v St ha hb
    obtain ⟨v2, S2, r2, hS2Rv, hS2Dp, fr2⟩ :=
      move_run (l := .splitMv) (next := .dom)
        (a := .Rv) (b := .Dp) rfl (by decide) v1 S1
    have hS1RvL : (S1 .Rv).length = p.length := by
      rw [hS1Rv, List.length_reverse]
    rw [hS1RvL] at r2
    have hS1Dp : S1 .Dp = [] := by
      rw [fr1 .Dp (by decide) (by decide),
        h0 .Dp (by decide) (by decide)]
    have hS2Dp' : S2 .Dp = p := by
      rw [hS2Dp, hS1Rv, List.reverse_reverse, hS1Dp,
        List.append_nil]
    have hS2X : S2 .X = r := by
      rw [fr2 .X (by decide) (by decide), hS1X]
    have hS2W : S2 .W = w := by
      rw [fr2 .W (by decide) (by decide),
        fr1 .W (by decide) (by decide), hW]
    have hS2Z0 : S2 .Z = [] := by
      rw [fr2 .Z (by decide) (by decide),
        fr1 .Z (by decide) (by decide),
        h0 .Z (by decide) (by decide)]
    have hS2Z : S2 .Z = (tbl []).reverse := by
      rw [hS2Z0]
      simp [tbl]
    have hS2A0 : S2 .A = [] := by
      rw [fr2 .A (by decide) (by decide),
        fr1 .A (by decide) (by decide),
        h0 .A (by decide) (by decide)]
    have hS2E0 : S2 .E = [] := by
      rw [fr2 .E (by decide) (by decide),
        fr1 .E (by decide) (by decide),
        h0 .E (by decide) (by decide)]
    have hS2R0 : S2 .R = [] := by
      rw [fr2 .R (by decide) (by decide),
        fr1 .R (by decide) (by decide),
        h0 .R (by decide) (by decide)]
    have hS2Y0 : S2 .Y = [] := by
      rw [fr2 .Y (by decide) (by decide),
        fr1 .Y (by decide) (by decide),
        h0 .Y (by decide) (by decide)]
    have hS2S10 : S2 .S1 = [] := by
      rw [fr2 .S1 (by decide) (by decide),
        fr1 .S1 (by decide) (by decide),
        h0 .S1 (by decide) (by decide)]
    have hS2S20 : S2 .S2 = [] := by
      rw [fr2 .S2 (by decide) (by decide),
        fr1 .S2 (by decide) (by decide),
        h0 .S2 (by decide) (by decide)]
    have htbl0 : (tbl []).length = 0 := by
      simp [tbl]
    obtain ⟨v3, S3, r3, hdomfr⟩ :=
      dom_run p w [] v2 S2 hS2Dp' hS2W hS2Z hS2A0 hS2Rv
        hS2E0 hS2R0 hS2Y0 hS2S10 hS2S20
    simp only [htbl0, add_zero] at r3
    cases hdom : domCheck p w with
    | none =>
      simp only [hdom, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at r3
      have hcspF : cspCheck x w = false := by
        simp [cspCheck_eq x w, hx, hdom]
      have hif : (if cspCheck x w then Lab.yes else Lab.no) =
          Lab.no := by
        simp [hcspF]
      rw [hif]
      have hr1 : RunLe prog (p.length + 1)
          ⟨some .split, v, St⟩ ⟨some .splitMv, v1, S1⟩ :=
        Run.le r1 le_rfl
      have hr2 : RunLe prog (p.length + 1)
          ⟨some .splitMv, v1, S1⟩ ⟨some .dom, v2, S2⟩ :=
        Run.le r2 le_rfl
      have hcomp := RunLe.trans (RunLe.trans hr1 hr2) r3
      refine ⟨v3, S3, RunLe.mono hcomp ?_⟩
      have hxlen : x.length = 2 * p.length + 1 + r.length := by
        rw [hxeq, List.length_append, length_delimit]
      nlinarith [hxlen, Nat.zero_le p.length, Nat.zero_le r.length,
        Nat.zero_le w.length, Nat.zero_le x.length,
        sq_nonneg (x.length + w.length + 1)]
    | some a =>
      simp only [hdom, Option.isSome_some, ↓reduceIte] at r3
      obtain ⟨hS3A, _, hfr3⟩ := hdomfr a hdom
      have h3X : S3 .X = r := by
        rw [hfr3 .X (by decide) (by decide) (by decide)
          (by decide) (by decide), hS2X]
      have h3A : S3 .A = tbl a := by
        rw [hS3A]
        simp
      have h3Rv : S3 .Rv = [] := by
        rw [hfr3 .Rv (by decide) (by decide) (by decide)
          (by decide) (by decide), hS2Rv]
      have h3C : S3 .C = [] := by
        rw [hfr3 .C (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .C (by decide) (by decide)]
        rw [fr1 .C (by decide) (by decide)]
        rw [h0 .C (by decide) (by decide)]
      have h3Jr : S3 .Jr = [] := by
        rw [hfr3 .Jr (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .Jr (by decide) (by decide)]
        rw [fr1 .Jr (by decide) (by decide)]
        rw [h0 .Jr (by decide) (by decide)]
      have h3J : S3 .J = [] := by
        rw [hfr3 .J (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .J (by decide) (by decide)]
        rw [fr1 .J (by decide) (by decide)]
        rw [h0 .J (by decide) (by decide)]
      have h3D : S3 .D = [] := by
        rw [hfr3 .D (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .D (by decide) (by decide)]
        rw [fr1 .D (by decide) (by decide)]
        rw [h0 .D (by decide) (by decide)]
      have h3S3 : S3 .S3 = [] := by
        rw [hfr3 .S3 (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .S3 (by decide) (by decide)]
        rw [fr1 .S3 (by decide) (by decide)]
        rw [h0 .S3 (by decide) (by decide)]
      have h3S4 : S3 .S4 = [] := by
        rw [hfr3 .S4 (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .S4 (by decide) (by decide)]
        rw [fr1 .S4 (by decide) (by decide)]
        rw [h0 .S4 (by decide) (by decide)]
      have h3T : S3 .T = [] := by
        rw [hfr3 .T (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .T (by decide) (by decide)]
        rw [fr1 .T (by decide) (by decide)]
        rw [h0 .T (by decide) (by decide)]
      have h3U : S3 .U = [] := by
        rw [hfr3 .U (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .U (by decide) (by decide)]
        rw [fr1 .U (by decide) (by decide)]
        rw [h0 .U (by decide) (by decide)]
      have h3V : S3 .V = [] := by
        rw [hfr3 .V (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .V (by decide) (by decide)]
        rw [fr1 .V (by decide) (by decide)]
        rw [h0 .V (by decide) (by decide)]
      have h3Pf : S3 .Pf = [] := by
        rw [hfr3 .Pf (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .Pf (by decide) (by decide)]
        rw [fr1 .Pf (by decide) (by decide)]
        rw [h0 .Pf (by decide) (by decide)]
      have h3Fr : S3 .Fr = [] := by
        rw [hfr3 .Fr (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .Fr (by decide) (by decide)]
        rw [fr1 .Fr (by decide) (by decide)]
        rw [h0 .Fr (by decide) (by decide)]
      have h3Qr : S3 .Qr = [] := by
        rw [hfr3 .Qr (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        rw [fr2 .Qr (by decide) (by decide)]
        rw [fr1 .Qr (by decide) (by decide)]
        rw [h0 .Qr (by decide) (by decide)]
      have h3S1 : S3 .S1 = [] := by
        rw [hfr3 .S1 (by decide) (by decide) (by decide)
          (by decide) (by decide), hS2S10]
      have h3S2 : S3 .S2 = [] := by
        rw [hfr3 .S2 (by decide) (by decide) (by decide)
          (by decide) (by decide), hS2S20]
      obtain ⟨v4, S4, r4⟩ :=
        cons_run a r v3 S3 h3X h3A h3Rv h3C h3Jr h3J h3D
          h3S3 h3S4 h3T h3U h3V h3Pf h3Fr h3Qr h3S1 h3S2
      have hcsp : cspCheck x w = conCheck a r := by
        simp [cspCheck_eq x w, hx, hdom]
      have hif : (if cspCheck x w then Lab.yes else Lab.no) =
          (if conCheck a r then Lab.yes else Lab.no) := by
        rw [hcsp]
      rw [hif]
      have hr1 : RunLe prog (p.length + 1)
          ⟨some .split, v, St⟩ ⟨some .splitMv, v1, S1⟩ :=
        Run.le r1 le_rfl
      have hr2 : RunLe prog (p.length + 1)
          ⟨some .splitMv, v1, S1⟩ ⟨some .dom, v2, S2⟩ :=
        Run.le r2 le_rfl
      have hcomp :=
        RunLe.trans (RunLe.trans (RunLe.trans hr1 hr2) r3) r4
      refine ⟨v4, S4, RunLe.mono hcomp ?_⟩
      have hxlen : x.length = 2 * p.length + 1 + r.length := by
        rw [hxeq, List.length_append, length_delimit]
      have htbl : (tbl a).length + a.length ≤ 4 * w.length :=
        cv_a1_tbl_of_dom hdom
      have hp1_le : p.length + 1 ≤ x.length + w.length + 1 := by
        omega
      have hpw_le : p.length + w.length + 1 ≤
          x.length + w.length + 1 := by
        omega
      have hr1_le : r.length + 1 ≤ x.length + w.length + 1 := by
        omega
      have htbl1 : (tbl a).length + a.length + 1 ≤
          4 * (x.length + w.length + 1) := by
        omega
      have hL3 : x.length + w.length + 1 ≤
          (x.length + w.length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) _
      have hT2 : ((tbl a).length + a.length + 1) ^ 2 ≤
          (4 * (x.length + w.length + 1)) ^ 2 := by
        nlinarith [htbl1,
          Nat.zero_le ((tbl a).length + a.length + 1),
          Nat.zero_le (x.length + w.length + 1)]
      have hRT2 : (r.length + 1) *
          ((tbl a).length + a.length + 1) ^ 2 ≤
          (x.length + w.length + 1) *
            (4 * (x.length + w.length + 1)) ^ 2 :=
        mul_le_mul hr1_le hT2 (Nat.zero_le _)
          (Nat.zero_le _)
      have hLIN : (p.length + 1 + (p.length + 1)) +
          8 * (p.length + w.length + 1) ≤
          10 * (x.length + w.length + 1) := by
        omega
      calc ((p.length + 1 + (p.length + 1)) +
            8 * (p.length + w.length + 1)) +
            16 * (r.length + 1) *
              ((tbl a).length + a.length + 1) ^ 2
          = ((p.length + 1 + (p.length + 1)) +
            8 * (p.length + w.length + 1)) +
            16 * ((r.length + 1) *
              ((tbl a).length + a.length + 1) ^ 2) := by
            ring
        _ ≤ 10 * (x.length + w.length + 1) +
            16 * ((x.length + w.length + 1) *
              (4 * (x.length + w.length + 1)) ^ 2) := by
            gcongr
        _ = 10 * (x.length + w.length + 1) +
            256 * (x.length + w.length + 1) ^ 3 := by
            ring
        _ ≤ 1024 * (x.length + w.length + 1) ^ 3 := by
            linarith [hL3,
              Nat.zero_le ((x.length + w.length + 1) ^ 3),
              Nat.zero_le (x.length + w.length + 1)]

end Cslib.Complexity.Karp.CspVerify

namespace Cslib.Complexity.Karp

open MetaMathlibExt.ComplexityTheory

/-- **The BINARY CONSTRAINT SATISFACTION verifier as a host component.** The component machine
whose stacks are the 24 stacks of the verifier, listed in order and each over `Bool`, and whose
labels and program are those of the verifier. -/
abbrev cspVerifyComp : Host.Comp where
  K := CspVerify.K
  Γ := fun _ => Bool
  finΓ := fun _ => inferInstance
  L := CspVerify.Lab
  prog := CspVerify.prog
  ks := [.X, .W, .Rv, .Dp, .E, .R, .Y, .S1, .S2, .Z, .A, .T, .C, .Jr, .J, .D, .S3, .S4, .U, .V,
    .Pf, .Fr, .Qr, .Junk]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/-- **The BINARY CONSTRAINT SATISFACTION check runs in polynomial time.** The map sending a pair
of bit strings $(x, w)$ to the verdict of the check is computable in polynomial time. -/
theorem isPolyTime_cspCheck :
    IsPolyTime fun q : List Bool × List Bool => CspVerify.cspCheck q.1 q.2 :=
  Host.isPolyTime_verifier (c := cspVerifyComp) (cX := .X) (cW := .W) (gX := id) (gW := id)
    (start := CspVerify.start) (yes := .yes) (no := .no) CspVerify.cspCheck
    (Polynomial.C 1024 * (Polynomial.X + 1) ^ 3) (by decide) (by decide) rfl rfl
    fun x w => by
      obtain ⟨v', S', r⟩ := CspVerify.run x w false (Function.update (Function.update
        (fun _ => []) CspVerify.K.X (x.map id)) CspVerify.K.W (w.map id)) (by simp) (by simp)
        (fun k hX hW => by simp [hX, hW])
      have hbound : (Polynomial.C 1024 * (Polynomial.X + 1) ^ 3).eval (x.length + w.length)
          = 1024 * (x.length + w.length + 1) ^ 3 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      exact ⟨v', S', r.mono (le_of_eq hbound.symm)⟩

end Cslib.Complexity.Karp

namespace MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- **BINARY CONSTRAINT SATISFACTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem binaryCsp_mem_NP : binaryCspDec ∈ Cslib.Complexity.NP :=
  ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1),
    fun q => Cslib.Complexity.Karp.CspVerify.cspCheck q.1 q.2,
    Cslib.Complexity.Karp.isPolyTime_cspCheck,
    fun x => by simpa using Cslib.Complexity.Karp.CspVerify.binaryCspDec_iff x⟩

end MetaMathlibExt.Complexity.NPComplete.BinaryCsp
