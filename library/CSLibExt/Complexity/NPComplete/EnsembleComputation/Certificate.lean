/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# ENSEMBLE COMPUTATION: certificates

A certificate for an instance `(m, C, J)` lists the results `zᵢ` of the union operations, last
operation first, one row per operation. A row lists the elements of `zᵢ` in increasing order as
labeled entries: the entry `2a + s` puts the element `a` into `zᵢ` from the first operand
(`s = 0`) or from the second (`s = 1`). The check `ok` asks that `0 < J`, that there are at most
`J` rows, that every member of `C` is strictly increasing with entries below `m`, is listed once
and equals the elements of some row, and that the elements of every row are strictly increasing
and below `m`, with each operand part a singleton or the elements of a later row.

* `ok_sound`: a passing certificate gives a well-formed feasible instance.
* `exists_ok`: a well-formed feasible instance has a passing certificate with at most `S` rows of
  at most `2 S` entries, each below `2 m`, where `S` is the total length of the members of `C`.
  If `J` is at least the number `∑ (|c| - 1)` of operations that build each member of `C` one
  element at a time, those operations are the certificate; otherwise the feasible sequence has
  fewer than `S` operations and is the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputation.Verification

/-! ### The check -/

/-- **Element of a labeled certificate entry.** A certificate for ENSEMBLE COMPUTATION writes each
element $a$ of the result of a union operation as a labeled entry $e = 2a + s$, with $s = 0$ when
$a$ comes from the first operand and $s = 1$ when it comes from the second. For a natural number
$e$, its element is $\lfloor e/2 \rfloor$.

Source: derived here. -/
def val (e : ℕ) : ℕ := e / 2

/-- **Operand side of a labeled certificate entry.** A certificate for ENSEMBLE COMPUTATION writes
each element $a$ of the result of a union operation as a labeled entry $e = 2a + s$, with $s = 0$
when $a$ comes from the first operand and $s = 1$ when it comes from the second. Writing booleans as
bits, with false as $0$ and true as $1$, the side of a natural number $e$ is $e \bmod 2$: false, for
the first operand, when $e$ is even, and true, for the second operand, when $e$ is odd.

Source: derived here. -/
def side (e : ℕ) : Bool := e % 2 == 1

/-- **Elements a certificate row takes from one operand.** A row of a certificate for ENSEMBLE
COMPUTATION is a finite list $w = (e_1, \dots, e_k)$ of natural numbers read as labeled entries: the
entry $e_i$ carries the element $\lfloor e_i/2 \rfloor$ and the side $e_i \bmod 2$, which is $0$
when the element comes from the first operand of the row's union operation and $1$ when it comes
from the second. For a side $b$, a boolean written as a bit with false as $0$ and true as $1$, the
part $\pi_b(w)$ is the list of the elements $\lfloor e_i/2 \rfloor$ of the entries with
$e_i \bmod 2 = b$, in their order in $w$.

Source: derived here. -/
def part (b : Bool) (z : List ℕ) : List ℕ := (z.filter fun e => side e == b).map val

/-- **Strictly increasing list between two bounds.** For natural numbers $m$ and $\ell$ and a finite
list $r = (a_1, \dots, a_k)$ of natural numbers, the test holds exactly when
$\ell \le a_1 < a_2 < \dots < a_k < m$. It holds for the empty list, whatever $m$ and $\ell$ are.

Source: derived here. -/
def rowOk (m : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, a :: r => decide (a < m) && decide (lo ≤ a) && rowOk m (a + 1) r

/-- **Admissible operand of a certificate row.** A row of a certificate for ENSEMBLE COMPUTATION is
a finite list of natural numbers read as labeled entries: the entry $e$ carries the element
$\lfloor e/2 \rfloor$, from the first operand of the row's union operation when $e$ is even and from
the second when $e$ is odd. For a row $u = (e_1, \dots, e_k)$ write
$\operatorname{el}(u) = (\lfloor e_1/2 \rfloor, \dots, \lfloor e_k/2 \rfloor)$, and for a side
$b \in \{0, 1\}$, a boolean written as a bit with false as $0$ and true as $1$, write $\pi_b(u)$ for
the list of the elements of the entries $e_i$ with $e_i \bmod 2 = b$, in their order in $u$. Given a
row $w$ and a finite list $L$ of rows, operand $b$ of $w$ is admissible exactly when $\pi_b(w)$ has
exactly one entry or $\pi_b(w) = \operatorname{el}(u)$, as lists, for some row $u$ of $L$.

Source: derived here. -/
def opOk (b : Bool) (z : List ℕ) (later : List (List ℕ)) : Bool :=
  (part b z).length == 1 || later.any fun r => r.map val == part b z

/-- **Row check of an ENSEMBLE COMPUTATION certificate.** A certificate is a finite list
$W = (w_1, \dots, w_r)$ of rows, which list the results of the union operations, last operation
first. Each row is a finite list of natural numbers read as labeled entries: the entry $e$ carries
the element $\lfloor e/2 \rfloor$, from the first operand of the row's union operation when $e$ is
even and from the second when $e$ is odd. For a row $w$ write $\operatorname{el}(w)$ for the list of
the elements of its entries, and $\pi_0(w)$ and $\pi_1(w)$ for the lists of the elements of its
entries from the first and from the second operand, each in the order of $w$. For a natural number
$m$, the check holds exactly when, for every $i \le r$, the list $\operatorname{el}(w_i)$ is
strictly increasing with entries below $m$, and for each $b \in \{0, 1\}$ the list $\pi_b(w_i)$ has
exactly one entry or equals $\operatorname{el}(w_k)$ for some $k > i$. It holds when $W$ is empty.

Source: derived here. -/
def checkW (m : ℕ) : List (List ℕ) → Bool
  | [] => true
  | z :: W => rowOk m 0 (z.map val) && opOk false z W && opOk true z W && checkW m W

/-- **Member check of an ENSEMBLE COMPUTATION certificate.** Let $m$ be a natural number, let
$C = (c_1, \dots, c_n)$ be a finite list of finite lists of natural numbers, the members of the
collection of an instance, and let $W$ be a finite list of certificate rows. Each row is a finite
list of natural numbers read as labeled entries, the entry $e$ carrying the element
$\lfloor e/2 \rfloor$; for a row $w$ write $\operatorname{el}(w)$ for the list of the elements of
its entries, in order. The check holds exactly when, for every $i \le n$, the list $c_i$ is strictly
increasing with entries below $m$, $c_i \ne c_k$ for every $k > i$, and $c_i = \operatorname{el}(w)$
for some row $w$ of $W$. It holds when $C$ is empty.

Source: derived here. -/
def checkC (m : ℕ) (W : List (List ℕ)) : List (List ℕ) → Bool
  | [] => true
  | c :: C => rowOk m 0 c && !C.contains c && W.any (fun r => r.map val == c) && checkC m W C

/-- **Certificate check for ENSEMBLE COMPUTATION.** An instance is a triple $(m, C, J)$ of a natural
number $m$, a finite list $C = (c_1, \dots, c_n)$ of finite lists of natural numbers, the members of
the collection, and a natural number $J$, the bound on the number of union operations. A certificate
is a finite list $W = (w_1, \dots, w_r)$ of rows, which list the results of the union operations,
last operation first. Each row is a finite list of natural numbers read as labeled entries: the
entry $e$ carries the element $\lfloor e/2 \rfloor$, from the first operand of the row's union
operation when $e$ is even and from the second when $e$ is odd. For a row $w$ write
$\operatorname{el}(w)$ for the list of the elements of its entries, and $\pi_0(w)$ and $\pi_1(w)$
for the lists of the elements of its entries from the first and from the second operand, each in the
order of $w$. The certificate passes the check exactly when $0 < J$, $r \le J$, and:

* for every $i \le n$, the list $c_i$ is strictly increasing with entries below $m$, $c_i \ne c_k$
  for every $k > i$, and $c_i = \operatorname{el}(w)$ for some row $w$ of $W$;
* for every $i \le r$, the list $\operatorname{el}(w_i)$ is strictly increasing with entries below
  $m$, and for each $b \in \{0, 1\}$ the list $\pi_b(w_i)$ has exactly one entry or equals
  $\operatorname{el}(w_k)$ for some $k > i$.

Source: derived here. -/
def ok (m J : ℕ) (C W : List (List ℕ)) : Bool :=
  decide (0 < J) && decide (W.length ≤ J) && checkC m W C && checkW m W

/-! ### Characterizations -/

private theorem rowOk_iff (m : ℕ) : ∀ (lo : ℕ) (r : List ℕ), rowOk m lo r = true ↔
    r.Pairwise (· < ·) ∧ (∀ a ∈ r, a < m) ∧ ∀ a ∈ r, lo ≤ a
  | lo, [] => by simp [rowOk]
  | lo, a :: r => by
    rw [rowOk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      rowOk_iff m (a + 1) r]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, Nat.succ_le_iff]
    constructor
    · rintro ⟨⟨ham, hlo⟩, hr, hrm, har⟩
      exact ⟨⟨har, hr⟩, ⟨ham, hrm⟩, hlo, fun b hb => hlo.trans (har b hb).le⟩
    · rintro ⟨⟨har, hr⟩, ⟨ham, hrm⟩, hlo, -⟩
      exact ⟨⟨ham, hlo⟩, hr, hrm, har⟩

private theorem opOk_iff (b : Bool) (z : List ℕ) (later : List (List ℕ)) :
    opOk b z later = true ↔ (part b z).length = 1 ∨ ∃ r ∈ later, r.map val = part b z := by
  simp [opOk]

private theorem checkW_iff (m : ℕ) : ∀ W : List (List ℕ), checkW m W = true ↔
    ∀ i (hi : i < W.length), rowOk m 0 (W[i].map val) = true ∧
      ∀ b, (part b W[i]).length = 1 ∨ ∃ r ∈ W.drop (i + 1), r.map val = part b W[i]
  | [] => by simp [checkW]
  | z :: W => by
    have hb : ∀ b, opOk b z W = true ↔
        (part b z).length = 1 ∨ ∃ r ∈ W, r.map val = part b z := fun b => opOk_iff b z W
    rw [checkW, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, checkW_iff m W]
    constructor
    · rintro ⟨⟨⟨hr, h₀⟩, h₁⟩, hW⟩ i hi
      cases i with
      | zero =>
        refine ⟨hr, fun b => ?_⟩
        cases b
        · simpa using (hb false).mp h₀
        · simpa using (hb true).mp h₁
      | succ i => simpa using hW i (by simpa using hi)
    · intro h
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, zero_add, List.drop_one, List.tail_cons] at h0
      refine ⟨⟨⟨h0.1, (hb false).mpr (h0.2 false)⟩, (hb true).mpr (h0.2 true)⟩, fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ, List.drop_succ_cons] at this
      exact this

private theorem checkW_append (m : ℕ) : ∀ (A B : List (List ℕ)), checkW m A = true →
    checkW m B = true → checkW m (A ++ B) = true
  | [], _, _, hB => hB
  | z :: A, B, hA, hB => by
    simp only [checkW, Bool.and_eq_true, List.cons_append] at hA ⊢
    obtain ⟨⟨⟨hr, h₀⟩, h₁⟩, hA⟩ := hA
    refine ⟨⟨⟨hr, ?_⟩, ?_⟩, checkW_append m A B hA hB⟩
    all_goals
      first
      | (rw [opOk_iff] at h₀ ⊢
         rcases h₀ with h | ⟨r, hr, he⟩
         · exact Or.inl h
         · exact Or.inr ⟨r, List.mem_append_left _ hr, he⟩)
      | (rw [opOk_iff] at h₁ ⊢
         rcases h₁ with h | ⟨r, hr, he⟩
         · exact Or.inl h
         · exact Or.inr ⟨r, List.mem_append_left _ hr, he⟩)

private theorem checkC_iff (m : ℕ) (W : List (List ℕ)) : ∀ C : List (List ℕ), checkC m W C = true ↔
    (∀ c ∈ C, rowOk m 0 c = true) ∧ C.Nodup ∧ ∀ c ∈ C, ∃ r ∈ W, r.map val = c
  | [] => by simp [checkC]
  | c :: C => by
    rw [checkC, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, checkC_iff m W C]
    have hc : C.contains c = false ↔ c ∉ C := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    simp only [Bool.not_eq_true', hc, List.any_eq_true, beq_iff_eq, List.mem_cons,
      forall_eq_or_imp, List.nodup_cons]
    tauto

/-! ### Soundness -/

private theorem mem_toSubset {m : ℕ} {c : List ℕ} {x : Fin m} : x ∈ toSubset m c ↔ (x : ℕ) ∈ c :=
  Finset.mem_filter_univ x

private theorem toSubset_singleton {m : ℕ} (a : Fin m) : toSubset m [a.val] = {a} := by
  ext x
  rw [mem_toSubset, Finset.mem_singleton, List.mem_singleton, Fin.val_inj]

private theorem toSubset_map_val (m : ℕ) (r : List ℕ) :
    toSubset m (r.map val) = toSubset m (part false r) ∪ toSubset m (part true r) := by
  ext x
  simp only [Finset.mem_union, mem_toSubset, part, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hx⟩
    cases hs : side e
    · exact Or.inl ⟨e, ⟨he, hs⟩, hx⟩
    · exact Or.inr ⟨e, ⟨he, hs⟩, hx⟩
  · rintro (⟨e, ⟨he, -⟩, h⟩ | ⟨e, ⟨he, -⟩, h⟩) <;> exact ⟨e, he, h⟩

private theorem disjoint_parts (m : ℕ) {r : List ℕ} (hr : (r.map val).Nodup) :
    Disjoint (toSubset m (part false r)) (toSubset m (part true r)) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  simp only [mem_toSubset, part, List.mem_map, List.mem_filter, beq_iff_eq] at h₁ h₂
  obtain ⟨e₁, ⟨he₁, hs₁⟩, hv₁⟩ := h₁
  obtain ⟨e₂, ⟨he₂, hs₂⟩, hv₂⟩ := h₂
  have := List.inj_on_of_nodup_map hr he₁ he₂ (hv₁.trans hv₂.symm)
  subst this
  rw [hs₁] at hs₂
  cases hs₂

/-- The row of operation `t`: rows are listed last operation first. -/
private def rowIdx (W : List (List ℕ)) (t : Fin W.length) : Fin W.length :=
  ⟨W.length - 1 - t, by omega⟩

private theorem rowIdx_rowIdx (W : List (List ℕ)) (t : Fin W.length) :
    rowIdx W (rowIdx W t) = t := by
  ext; simp only [rowIdx]; omega

/-- The result of operation `t`: the elements of its row. -/
private def zOf (m : ℕ) (W : List (List ℕ)) (t : Fin W.length) : Finset (Fin m) :=
  toSubset m (W[rowIdx W t].map val)

open Classical in
/-- Operand `b` of operation `t`: a singleton when the part is one element, otherwise the earlier
operation whose row lists the part. -/
private noncomputable def operand (m : ℕ) (W : List (List ℕ)) (b : Bool)
    (t : Fin W.length) : Fin m ⊕ Fin W.length :=
  if h₁ : ∃ a : Fin m, part b W[rowIdx W t] = [a.val] then .inl h₁.choose
  else if h₂ : ∃ k : Fin W.length, rowIdx W t < k ∧ W[k].map val = part b W[rowIdx W t] then
    .inr (rowIdx W h₂.choose)
  else .inr t

private theorem operand_cases {m : ℕ} {W : List (List ℕ)} (hW : checkW m W = true)
    (b : Bool) (t : Fin W.length) :
    (∃ a : Fin m, part b W[rowIdx W t] = [a.val]) ∨
      ∃ k : Fin W.length, rowIdx W t < k ∧ W[k].map val = part b W[rowIdx W t] := by
  rw [checkW_iff] at hW
  obtain ⟨hr, hb⟩ := hW (rowIdx W t) (rowIdx W t).isLt
  rcases hb b with h₁ | ⟨r, hr', he⟩
  · left
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h₁
    have hm := ((rowOk_iff m 0 _).mp hr).2.1
    have hpart : a ∈ part b W[(rowIdx W t : ℕ)] := by
      rw [ha]; exact List.mem_singleton_self a
    simp only [part, List.mem_map, List.mem_filter] at hpart
    obtain ⟨e, ⟨he, -⟩, hea⟩ := hpart
    refine ⟨⟨a, hm a ?_⟩, ?_⟩
    · rw [← hea]; exact List.mem_map_of_mem he
    · simpa using ha
  · right
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hr'
    rw [List.getElem_drop] at he
    simp only [List.length_drop] at hn
    exact ⟨⟨rowIdx W t + 1 + n, by omega⟩, by rw [Fin.lt_def]; dsimp only; omega,
      by simpa using he⟩

private theorem operand_value {m : ℕ} {W : List (List ℕ)} (hW : checkW m W = true)
    (b : Bool) (t : Fin W.length) :
    operandValue (zOf m W) (operand m W b t) = toSubset m (part b W[rowIdx W t]) := by
  simp only [operand]
  split_ifs with h₁ h₂
  · have hs := h₁.choose_spec
    generalize h₁.choose = a at hs ⊢
    rw [operandValue, hs, toSubset_singleton]
  · have hs := h₂.choose_spec.2
    generalize h₂.choose = k at hs ⊢
    simp only [operandValue, zOf, rowIdx_rowIdx, hs]
  · exfalso
    rcases operand_cases hW b t with h | h
    · exact h₁ h
    · exact h₂ h

private theorem operand_lt {m : ℕ} {W : List (List ℕ)} (hW : checkW m W = true)
    (b : Bool) (t k : Fin W.length) (he : operand m W b t = .inr k) : k < t := by
  simp only [operand] at he
  split_ifs at he with h₁ h₂
  · have hlt := h₂.choose_spec.1
    generalize h₂.choose = k' at hlt he
    cases he
    simp only [rowIdx, Fin.lt_def] at hlt ⊢
    omega
  · exfalso
    rcases operand_cases hW b t with h | h
    · exact h₁ h
    · exact h₂ h

/-- **Soundness of the certificate check.** Let $m$ and $J$ be natural numbers, let $C$ be a finite
list of finite lists of natural numbers, and let $W$ be a finite list of rows that passes the
certificate check for the instance $(m, C, J)$ of ENSEMBLE COMPUTATION. The certificate check for
$(m, C, J)$ asks of a finite list $W$ of rows that $0 < J$, that $W$ have at most $J$ rows, that
every member of $C$ be strictly increasing with entries below $m$, listed once and equal to the list
of elements of some row, and that the elements of every row be strictly increasing and below $m$,
with each operand part (the list of the elements a row takes from one operand) a single element or
the list of elements of a later row. Here a row is a finite list of natural numbers read as labeled
entries: the entry $e$ carries the element $\lfloor e/2 \rfloor$, from the first operand when $e$ is
even and from the second when $e$ is odd. Then the instance is well formed and feasible. Well formed
means that every member of $C$ is strictly increasing with entries below $m$, no member is listed
twice, and $0 < J$. Feasible means that for some $j \le J$ there are subsets $z_1, \dots, z_j$ of
$A = \{0, \dots, m - 1\}$ and operands $x_t$, $y_t$ for $t = 1, \dots, j$, each a singleton $\{a\}$
with $a \in A$ or an earlier set $z_k$ with $k < t$, such that $x_t$ and $y_t$ are disjoint and
$z_t = x_t \cup y_t$ for every $t$, and for every member $c$ of $C$ some $z_t$ is the set of the
entries of $c$ that lie in $A$.

Source: derived here. -/
theorem ok_sound {m J : ℕ} {C W : List (List ℕ)} (h : ok m J C W = true) :
    WellFormed (m, C, J) ∧ EnsembleComputationFeasible (m, C, J) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hJ, hlen⟩, hC⟩, hW⟩ := h
  rw [checkC_iff] at hC
  obtain ⟨hCr, hCn, hCW⟩ := hC
  refine ⟨⟨fun c hc => ?_, hCn, hJ⟩, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := (rowOk_iff m 0 c).mp (hCr c hc)
    exact ⟨h₁, h₂⟩
  refine ⟨W.length, hlen, zOf m W, operand m W false, operand m W true, operand_lt hW false,
    operand_lt hW true, fun t => ?_, fun t => ?_, fun c hc => ?_⟩
  · rw [operand_value hW, operand_value hW]
    have hr := ((checkW_iff m W).mp hW (rowIdx W t) (rowIdx W t).isLt).1
    exact disjoint_parts m ((rowOk_iff m 0 _).mp hr).1.nodup
  · rw [operand_value hW, operand_value hW]
    exact toSubset_map_val m _
  · obtain ⟨r, hr, he⟩ := hCW c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨rowIdx W ⟨i, hi⟩, ?_⟩
    simp only [zOf, rowIdx_rowIdx, ← he]
    rfl

/-! ### Completeness -/

/-- The row adding the element `a` to the elements `pre`: the elements `pre` come from the first
operand and `a` from the second. -/
private def addRow (pre : List ℕ) (a : ℕ) : List ℕ := pre.map (2 * ·) ++ [2 * a + 1]

/-- The rows that build `pre ++ r` from `pre` one element at a time, last row first. -/
private def chain (pre : List ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | a :: r => chain (pre ++ [a]) r ++ [addRow pre a]

/-- The rows that build every member of `C` one element at a time. -/
private def triv : List (List ℕ) → List (List ℕ)
  | [] => []
  | [] :: C => triv C
  | (a :: r) :: C => chain [a] r ++ triv C

private theorem val_two_mul (a : ℕ) : val (2 * a) = a := by simp [val]

private theorem side_two_mul (a : ℕ) : side (2 * a) = false := by simp [side]

private theorem val_two_mul_add_one (a : ℕ) : val (2 * a + 1) = a := by simp only [val]; omega

private theorem side_two_mul_add_one (a : ℕ) : side (2 * a + 1) = true := by
  simp [side]

private theorem addRow_val (pre : List ℕ) (a : ℕ) : (addRow pre a).map val = pre ++ [a] := by
  simp [addRow, Function.comp_def, val_two_mul, val_two_mul_add_one]

private theorem addRow_part_false (pre : List ℕ) (a : ℕ) : part false (addRow pre a) = pre := by
  simp [part, addRow, List.filter_map, Function.comp_def, side_two_mul, side_two_mul_add_one,
    val_two_mul]

private theorem addRow_part_true (pre : List ℕ) (a : ℕ) : part true (addRow pre a) = [a] := by
  simp [part, addRow, List.filter_map, Function.comp_def, side_two_mul, side_two_mul_add_one,
    val_two_mul_add_one]

private theorem rowOk_append_left {m : ℕ} {l₁ l₂ : List ℕ} (h : rowOk m 0 (l₁ ++ l₂) = true) :
    rowOk m 0 l₁ = true := by
  rw [rowOk_iff] at h ⊢
  obtain ⟨h₁, h₂, -⟩ := h
  exact ⟨(List.pairwise_append.mp h₁).1, fun a ha => h₂ a (List.mem_append_left _ ha),
    fun a _ => Nat.zero_le a⟩

private theorem chain_checkW (m : ℕ) : ∀ (r pre : List ℕ) (T : List (List ℕ)),
    (pre.length = 1 ∨ ∃ t ∈ T, t.map val = pre) → checkW m T = true →
      rowOk m 0 (pre ++ r) = true → checkW m (chain pre r ++ T) = true
  | [], _, _, _, hT, _ => hT
  | a :: r, pre, T, hpre, hT, hr => by
    rw [chain, List.append_assoc, List.singleton_append]
    refine chain_checkW m r (pre ++ [a]) _ (Or.inr ⟨_, List.mem_cons_self .., addRow_val pre a⟩)
      ?_ (by simpa using hr)
    simp only [checkW, Bool.and_eq_true, opOk_iff, addRow_val, addRow_part_false,
      addRow_part_true, List.length_singleton, true_or, and_true]
    exact ⟨⟨rowOk_append_left (l₂ := r) (by simpa using hr), hpre⟩, hT⟩

private theorem chain_mem : ∀ (r pre : List ℕ), r ≠ [] →
    ∃ t ∈ chain pre r, t.map val = pre ++ r
  | [], _, h => absurd rfl h
  | [a], pre, _ => ⟨addRow pre a, by simp [chain], addRow_val pre a⟩
  | a :: b :: r, pre, _ => by
    obtain ⟨t, ht, he⟩ := chain_mem (b :: r) (pre ++ [a]) (by simp)
    exact ⟨t, by rw [chain]; exact List.mem_append_left _ ht, by simpa using he⟩

private theorem chain_length : ∀ (r pre : List ℕ), (chain pre r).length = r.length
  | [], _ => rfl
  | a :: r, pre => by simp [chain, chain_length r]

private theorem chain_rows : ∀ (r pre : List ℕ), ∀ t ∈ chain pre r,
    t.length ≤ (pre ++ r).length ∧ ∀ e ∈ t, val e ∈ pre ++ r
  | [], _, t, ht => by simp [chain] at ht
  | a :: r, pre, t, ht => by
    rw [chain, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · have := chain_rows r (pre ++ [a]) t ht
      simpa using this
    · refine ⟨by simp [addRow], fun e he => ?_⟩
      have : val e ∈ (addRow pre a).map val := List.mem_map_of_mem he
      rw [addRow_val] at this
      simpa using List.mem_append.mp this |>.elim (fun h => Or.inl h) (fun h => by simp_all)

private theorem triv_checkW (m : ℕ) : ∀ C : List (List ℕ), (∀ c ∈ C, rowOk m 0 c = true) →
    checkW m (triv C) = true
  | [], _ => rfl
  | [] :: C, h => triv_checkW m C fun c hc => h c (List.mem_cons_of_mem _ hc)
  | (a :: r) :: C, h =>
    chain_checkW m r [a] _ (Or.inl rfl)
      (triv_checkW m C fun c hc => h c (List.mem_cons_of_mem _ hc))
      (h _ List.mem_cons_self)

private theorem triv_mem : ∀ C : List (List ℕ), ∀ c ∈ C, 2 ≤ c.length →
    ∃ t ∈ triv C, t.map val = c
  | [], _, hc, _ => by simp at hc
  | c' :: C, c, hc, h2 => by
    rcases List.mem_cons.mp hc with rfl | hc
    · match c, h2 with
      | a :: b :: r, _ =>
        obtain ⟨t, ht, he⟩ := chain_mem (b :: r) [a] (by simp)
        exact ⟨t, List.mem_append_left _ ht, he⟩
    · obtain ⟨t, ht, he⟩ := triv_mem C c hc h2
      refine ⟨t, ?_, he⟩
      match c' with
      | [] => exact ht
      | a :: r => exact List.mem_append_right _ ht

private theorem triv_length : ∀ C : List (List ℕ),
    (triv C).length = (C.map fun c => c.length - 1).sum
  | [] => rfl
  | [] :: C => by simp [triv, triv_length C]
  | (a :: r) :: C => by simp [triv, chain_length, triv_length C]

private theorem triv_rows : ∀ C : List (List ℕ), ∀ t ∈ triv C, ∃ c ∈ C,
    t.length ≤ c.length ∧ ∀ e ∈ t, val e ∈ c
  | [], t, ht => by simp [triv] at ht
  | [] :: C, t, ht => by
    obtain ⟨c, hc, h⟩ := triv_rows C t ht
    exact ⟨c, List.mem_cons_of_mem _ hc, h⟩
  | (a :: r) :: C, t, ht => by
    rw [triv, List.mem_append] at ht
    rcases ht with ht | ht
    · exact ⟨a :: r, List.mem_cons_self, by simpa using chain_rows r [a] t ht⟩
    · obtain ⟨c, hc, h⟩ := triv_rows C t ht
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-! ### Certificates from a feasible sequence -/

section FromSequence

variable {m j : ℕ}

/-- The elements of a set of `Fin m` in increasing order, as natural numbers. -/
private def sortedVals (s : Finset (Fin m)) : List ℕ := (s.sort (· ≤ ·)).map Fin.val

private theorem sortedVals_pairwise (s : Finset (Fin m)) : (sortedVals s).Pairwise (· < ·) :=
  ((Finset.sortedLT_sort s).pairwise).map _ fun _ _ h => h

private theorem mem_sortedVals {s : Finset (Fin m)} {a : ℕ} :
    a ∈ sortedVals s ↔ ∃ h : a < m, (⟨a, h⟩ : Fin m) ∈ s := by
  simp only [sortedVals, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.isLt, hu⟩
  · rintro ⟨h, hs⟩
    exact ⟨_, hs, rfl⟩

private theorem sortedVals_toSubset {c : List ℕ} (hc : c.Pairwise (· < ·)) (hm : ∀ a ∈ c, a < m) :
    sortedVals (toSubset m c) = c := by
  refine (sortedVals_pairwise _).eq_of_mem_iff hc fun a => ?_
  rw [mem_sortedVals]
  constructor
  · rintro ⟨h, hs⟩
    exact mem_toSubset.mp hs
  · intro ha
    exact ⟨hm a ha, mem_toSubset.mpr ha⟩

private theorem sortedVals_singleton (a : Fin m) : sortedVals ({a} : Finset (Fin m)) = [a.val] := by
  simp [sortedVals]

variable (z : Fin j → Finset (Fin m)) (x y : Fin j → Fin m ⊕ Fin j)

/-- The row of operation `t`: the elements of `z t` in increasing order, each labeled `0` when it
comes from the first operand and `1` when it comes from the second operand `y t`. -/
private def rowOf (t : Fin j) : List ℕ :=
  ((z t).sort (· ≤ ·)).map fun a => 2 * a.val + (decide (a ∈ operandValue z (y t))).toNat

private theorem val_two_mul_add (a : ℕ) (s : Bool) : val (2 * a + s.toNat) = a := by
  cases s <;> simp only [val, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem side_two_mul_add (a : ℕ) (s : Bool) : side (2 * a + s.toNat) = s := by
  cases s <;> simp [side]

private theorem rowOf_val (t : Fin j) : (rowOf z y t).map val = sortedVals (z t) := by
  simp [rowOf, sortedVals, Function.comp_def, val_two_mul_add]

private theorem mem_part_rowOf (t : Fin j) (b : Bool) (a : ℕ) :
    a ∈ part b (rowOf z y t) ↔
      ∃ u ∈ z t, decide (u ∈ operandValue z (y t)) = b ∧ u.val = a := by
  simp only [part, rowOf, List.filter_map, List.map_map, List.mem_map, List.mem_filter,
    Finset.mem_sort, Function.comp_apply, side_two_mul_add, val_two_mul_add, beq_iff_eq,
    and_assoc]

private theorem part_sublist (b : Bool) (r : List ℕ) : (part b r).Sublist (r.map val) :=
  List.filter_sublist.map val

private theorem part_rowOf
    (hdisj : ∀ t, Disjoint (operandValue z (x t)) (operandValue z (y t)))
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) (t : Fin j) (b : Bool) :
    part b (rowOf z y t) = sortedVals (operandValue z (cond b (y t) (x t))) := by
  refine ((sortedVals_pairwise (z t)).sublist ?_).eq_of_mem_iff (sortedVals_pairwise _)
    fun a => ?_
  · rw [← rowOf_val z y t]; exact part_sublist b _
  rw [mem_part_rowOf, mem_sortedVals]
  have hd := Finset.disjoint_left.mp (hdisj t)
  constructor
  · rintro ⟨u, hu, hb, rfl⟩
    refine ⟨u.isLt, ?_⟩
    rw [hz t, Finset.mem_union] at hu
    cases b
    · simp only [decide_eq_false_iff_not] at hb
      simpa [hb] using hu
    · simpa using hb
  · rintro ⟨h, hu⟩
    refine ⟨⟨a, h⟩, ?_, ?_, rfl⟩
    · rw [hz t, Finset.mem_union]
      cases b
      · exact Or.inl hu
      · exact Or.inr hu
    · cases b
      · simpa using hd hu
      · simpa using hu

/-- The leaves of a sequence: the elements that some operation takes as a singleton operand. -/
private def leaves : Finset (Fin m) :=
  Finset.univ.biUnion fun s : Fin j =>
    (match x s with | .inl a => {a} | .inr _ => ∅) ∪ (match y s with | .inl a => {a} | .inr _ => ∅)

private theorem card_leaves : (leaves x y).card ≤ 2 * j := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun s _ => (Finset.card_union_le _ _).trans ?_).trans
    (show ∑ _s : Fin j, 2 = 2 * j by simp [mul_comm]).le
  split <;> split <;> simp

private theorem subset_leaves (hx : ∀ t k, x t = .inr k → k < t) (hy : ∀ t k, y t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) :
    ∀ n (t : Fin j), t.val = n → z t ⊆ leaves x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    have hs : ∀ s : Fin j, ∀ o : Fin m ⊕ Fin j, (o = x s ∨ o = y s) → (∀ k, o = .inr k → k < t) →
        operandValue z o ⊆ leaves x y := by
      intro s o ho hlt
      cases o with
      | inl a =>
        intro u hu
        rw [operandValue, Finset.mem_singleton] at hu
        subst hu
        rw [leaves, Finset.mem_biUnion]
        refine ⟨s, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_union]
        rcases ho with h | h
        · left; rw [← h]; exact Finset.mem_singleton_self _
        · right; rw [← h]; exact Finset.mem_singleton_self _
      | inr k => exact ih k.val (ht ▸ hlt k rfl) k rfl
    rw [hz t]
    exact Finset.union_subset (hs t _ (Or.inl rfl) (hx t)) (hs t _ (Or.inr rfl) (hy t))

private theorem nonempty_z (hx : ∀ t k, x t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) :
    ∀ n (t : Fin j), t.val = n → (operandValue z (x t)).Nonempty := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    cases h : x t with
    | inl a => exact Finset.singleton_nonempty a
    | inr k =>
      rw [operandValue, hz k]
      exact (ih k.val (ht ▸ hx t k h) k rfl).mono Finset.subset_union_left

private theorem two_le_card (hx : ∀ t k, x t = .inr k → k < t) (hy : ∀ t k, y t = .inr k → k < t)
    (hdisj : ∀ t, Disjoint (operandValue z (x t)) (operandValue z (y t)))
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) (t : Fin j) :
    2 ≤ (z t).card := by
  have hyx : ∀ t, z t = operandValue z (y t) ∪ operandValue z (x t) := fun t => by
    rw [hz t, Finset.union_comm]
  have h₁ := nonempty_z z x y hx hz t.val t rfl
  have h₂ := nonempty_z z y x hy hyx t.val t rfl
  rw [hz t, Finset.card_union_of_disjoint (hdisj t)]
  have := h₁.card_pos
  have := h₂.card_pos
  omega

private theorem card_toSubset_le (c : List ℕ) : (toSubset m c).card ≤ c.length := by
  refine (Finset.card_le_card_of_injOn Fin.val (t := c.toFinset) (fun a ha => ?_)
    Fin.val_injective.injOn).trans (List.toFinset_card_le c)
  exact List.mem_toFinset.mpr (mem_toSubset.mp ha)

end FromSequence

private theorem sum_pred_le (C : List (List ℕ)) :
    (C.map fun c => c.length - 1).sum ≤ (C.map List.length).sum := by
  induction C with
  | nil => simp
  | cons d C ih => simp only [List.map_cons, List.sum_cons]; omega

/-- **Completeness of the certificate check.** Let $m$ and $J$ be natural numbers and let $C$ be a
finite list of finite lists of natural numbers such that the instance $(m, C, J)$ of ENSEMBLE
COMPUTATION is well formed and feasible. Well formed means that every member of $C$ is strictly
increasing with entries below $m$, no member is listed twice, and $0 < J$. Feasible means that for
some $j \le J$ there are subsets $z_1, \dots, z_j$ of $A = \{0, \dots, m - 1\}$ and operands $x_t$,
$y_t$ for $t = 1, \dots, j$, each a singleton $\{a\}$ with $a \in A$ or an earlier set $z_k$ with
$k < t$, such that $x_t$ and $y_t$ are disjoint and $z_t = x_t \cup y_t$ for every $t$, and for
every member $c$ of $C$ some $z_t$ is the set of the entries of $c$ that lie in $A$. The certificate
check for $(m, C, J)$ asks of a finite list $W$ of rows that $0 < J$, that $W$ have at most $J$
rows, that every member of $C$ be strictly increasing with entries below $m$, listed once and equal
to the list of elements of some row, and that the elements of every row be strictly increasing and
below $m$, with each operand part (the list of the elements a row takes from one operand) a single
element or the list of elements of a later row. Here a row is a finite list of natural numbers read
as labeled entries: the entry $e$ carries the element $\lfloor e/2 \rfloor$, from the first operand
when $e$ is even and from the second when $e$ is odd. Let $S$ be the sum of the lengths of the
members of $C$. Then some finite list $W$ of rows passes the certificate check for $(m, C, J)$, has
at most $S$ rows, each of at most $2S$ entries, and has all its entries below $2m$.

Source: derived here. -/
theorem exists_ok {m J : ℕ} {C : List (List ℕ)} (hw : WellFormed (m, C, J))
    (hf : EnsembleComputationFeasible (m, C, J)) :
    ∃ W : List (List ℕ), ok m J C W = true ∧ W.length ≤ (C.map List.length).sum ∧
      (∀ r ∈ W, r.length ≤ 2 * (C.map List.length).sum) ∧ ∀ r ∈ W, ∀ e ∈ r, e < 2 * m := by
  obtain ⟨hwC, hnd, hJ⟩ := hw
  obtain ⟨j, hjJ, z, x, y, hx, hy, hdisj, hz, hc⟩ := hf
  change j ≤ J at hjJ
  have hrow : ∀ c ∈ C, rowOk m 0 c = true := fun c hc' =>
    (rowOk_iff m 0 c).mpr ⟨(hwC c hc').1, (hwC c hc').2, by simp⟩
  by_cases hS : (C.map fun c => c.length - 1).sum ≤ J
  · -- build every member one element at a time
    refine ⟨triv C, ?_, ?_, fun r hr => ?_, fun r hr e he => ?_⟩
    · simp only [ok, Bool.and_eq_true, decide_eq_true_eq, triv_length]
      refine ⟨⟨⟨hJ, hS⟩, (checkC_iff m _ C).mpr ⟨hrow, hnd, fun c hc' => triv_mem C c hc' ?_⟩⟩,
        triv_checkW m C hrow⟩
      obtain ⟨t, ht⟩ := hc c hc'
      exact (two_le_card z x y hx hy hdisj hz t).trans (ht ▸ card_toSubset_le c)
    · rw [triv_length]; exact sum_pred_le C
    · obtain ⟨c, hc', hl, -⟩ := triv_rows C r hr
      exact hl.trans ((List.le_sum_of_mem (List.mem_map_of_mem hc')).trans (by omega))
    · obtain ⟨c, hc', -, hv⟩ := triv_rows C r hr
      have := (hwC c hc').2 _ (hv e he)
      simp only [val] at this
      omega
  · -- the feasible sequence has fewer operations than `C` has entries
    have hjS : j ≤ (C.map List.length).sum := by
      have := sum_pred_le C; omega
    let W := (List.ofFn (rowOf z y)).reverse
    have hWi : ∀ i (hi : i < W.length), W[i] = rowOf z y ⟨j - 1 - i, by simp [W] at hi; omega⟩ := by
      intro i hi
      simp [W, List.getElem_reverse]
    have hWl : W.length = j := by simp [W]
    have hmem : ∀ r ∈ W, ∃ t, r = rowOf z y t := by
      intro r hr
      simp only [W, List.mem_reverse, List.mem_ofFn] at hr
      obtain ⟨t, rfl⟩ := hr
      exact ⟨t, rfl⟩
    refine ⟨W, ?_, by omega, fun r hr => ?_, fun r hr e he => ?_⟩
    · simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hJ, hWl ▸ hjJ⟩, (checkC_iff m W C).mpr ⟨hrow, hnd, fun c hc' => ?_⟩⟩, ?_⟩
      · obtain ⟨t, ht⟩ := hc c hc'
        refine ⟨rowOf z y t, by simp [W], ?_⟩
        rw [rowOf_val, ht, sortedVals_toSubset (hwC c hc').1 (hwC c hc').2]
      · rw [checkW_iff]
        intro i hi
        rw [hWi i hi]
        set t : Fin j := ⟨j - 1 - i, _⟩ with htdef
        refine ⟨?_, fun b => ?_⟩
        · rw [rowOf_val, rowOk_iff]
          refine ⟨sortedVals_pairwise _, fun a ha => (mem_sortedVals.mp ha).1, by simp⟩
        · rw [part_rowOf z x y hdisj hz]
          cases ho : cond b (y t) (x t) with
          | inl a => left; rw [operandValue, sortedVals_singleton]; rfl
          | inr k =>
            right
            have hkt : k < t := by
              cases b
              · exact hx t k ho
              · exact hy t k ho
            refine ⟨rowOf z y k, ?_, by rw [rowOf_val]; rfl⟩
            rw [List.mem_iff_getElem]
            have hk' : j - 1 - k.val - (i + 1) < (W.drop (i + 1)).length := by
              simp only [List.length_drop, hWl, Fin.lt_def, htdef] at hkt ⊢
              omega
            refine ⟨j - 1 - k.val - (i + 1), hk', ?_⟩
            rw [List.getElem_drop, hWi]
            congr 1
            ext
            simp only [Fin.lt_def, htdef] at hkt ⊢
            omega
    · obtain ⟨t, rfl⟩ := hmem r hr
      rw [rowOf, List.length_map, Finset.length_sort]
      exact ((Finset.card_le_card (subset_leaves z x y hx hy hz t.val t rfl)).trans
        (card_leaves x y)).trans (by omega)
    · obtain ⟨t, rfl⟩ := hmem r hr
      simp only [rowOf, List.mem_map] at he
      obtain ⟨u, -, rfl⟩ := he
      have hu := u.isLt
      generalize decide (u ∈ operandValue z (y t)) = s
      cases s <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputation.Verification
