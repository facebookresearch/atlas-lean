/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# FEASIBLE REGISTER ASSIGNMENT belongs to NP

An instance `(n, A, K, f)` gives a digraph on the vertices `0, …, n - 1` by its arc list `A`, the
bound `K`, and the register `f u` of each vertex `u`, where an arc `(v, u)` makes `u` an operand of
`v`. A certificate is a list `P` of numbers that puts the computation of the vertex `u` at step
`P u + 1`. It gives no register sets: the check takes as held after step `k` the vertices computed
by then that are computed at step `k`, or are no arc's operand, or are an operand of a vertex
computed after step `k` (`held`). The check `check ((n, A, K, f), P)` asks that

* `A` has no repeated arc, the endpoints of its arcs are below `n`, `0 < K`, and `f` has `n`
  entries, each below `K`;
* `P` has `n` entries, each below `n`, with no repetition;
* the operands of every vertex are computed before it;
* after each step, no two of the vertices of `held` have the same register.

The check tests neither that the digraph has no cycle nor that at most `K` vertices are held after a
step. Both follow: each operand of a vertex is computed before it, and the vertices held after a
step have distinct registers below `K`.

* `check_sound`: an instance with a certificate that passes the check is well-formed and has a
  computation that uses the register assignment.
* `check_complete`: a well-formed instance with such a computation has a certificate that passes
  the check, of encoded length at most `N (2 N + 1)` for an instance of encoded length `N`.
* `feasibleRegisterAssignment_mem_NP`: the problem belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency (Graph)

/-! ### The check -/

/-- When each vertex `u` is computed at step `P u + 1`, with `P u = 0` past the end of the list `P`:
the vertex `u` is computed by step `k`, and it is computed at step `k`, or is no arc's operand, or
is an operand of a vertex computed after step `k`. -/
private def held (A : List (ℕ × ℕ)) (P : List ℕ) (k u : ℕ) : Bool :=
  decide (P.getD u 0 < k) &&
    (decide (P.getD u 0 + 1 = k) || !A.any (fun e => decide (e.2 = u)) ||
      A.any fun e => decide (e.2 = u) && decide (k ≤ P.getD e.1 0))

/-- The check of a certificate `z.2` against a decoded instance `z.1`. -/
private def check (z : FeasibleRegisterAssignmentInstance × List ℕ) : Bool :=
  decide z.1.2.1.Nodup && z.1.2.1.all (fun a => decide (a.1 < z.1.1) && decide (a.2 < z.1.1)) &&
    decide (0 < z.1.2.2.1) && decide (z.1.2.2.2.length = z.1.1) &&
    z.1.2.2.2.all (fun r => decide (r < z.1.2.2.1)) &&
    decide (z.2.length = z.1.1) && z.2.all (fun t => decide (t < z.1.1)) && decide z.2.Nodup &&
    z.1.2.1.all (fun a => decide (z.2.getD a.2 0 < z.2.getD a.1 0)) &&
    z.2.all fun t => (List.range z.2.length).all fun u => (List.range z.2.length).all fun w =>
      !held z.1.2.1 z.2 (t + 1) u || !held z.1.2.1 z.2 (t + 1) w ||
        !decide (z.1.2.2.2.getD u 0 = z.1.2.2.2.getD w 0) || decide (u = w)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check held
  simp only [← List.dedup_eq_self]
  fun_prop

private theorem held_iff {A : List (ℕ × ℕ)} {P : List ℕ} {k u : ℕ} : held A P k u = true ↔
    P.getD u 0 < k ∧ (P.getD u 0 + 1 = k ∨ (∀ e ∈ A, e.2 ≠ u) ∨
      ∃ e ∈ A, e.2 = u ∧ k ≤ P.getD e.1 0) := by
  simp [held, or_assoc]

private theorem check_iff {n K : ℕ} {A : List (ℕ × ℕ)} {f P : List ℕ} :
    check ((n, A, K, f), P) = true ↔
      (A.Nodup ∧ (∀ a ∈ A, a.1 < n ∧ a.2 < n) ∧ 0 < K ∧ f.length = n ∧ ∀ r ∈ f, r < K) ∧
        P.length = n ∧ (∀ t ∈ P, t < n) ∧ P.Nodup ∧ (∀ a ∈ A, P.getD a.2 0 < P.getD a.1 0) ∧
        ∀ t ∈ P, ∀ u < P.length, ∀ w < P.length, held A P (t + 1) u = true →
          held A P (t + 1) w = true → f.getD u 0 = f.getD w 0 → u = w := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range, ← Bool.not_eq_true, or_assoc, and_assoc]
  simp only [← imp_iff_not_or]

/-! ### Soundness -/

/-- **Soundness.** An instance with a certificate that passes the check is well-formed and has a
computation that uses the given register assignment. -/
private theorem check_sound {i : FeasibleRegisterAssignmentInstance} {P : List ℕ}
    (h : check (i, P) = true) : WellFormed i ∧ FeasibleRegisterAssignmentFeasible i := by
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨⟨hAnd, hA, hK, hfl, hfK⟩, hPl, hPn, hPnd, hlt, hreg⟩ := check_iff.1 h
  have hget (u : Fin n) : P.getD u 0 = P[(u : ℕ)]'(by omega) := List.getD_eq_getElem ..
  have hmem (u : Fin n) : P.getD u 0 ∈ P := hget u ▸ List.getElem_mem _
  -- The steps of the vertices, counted from `0`, and the ordering they give.
  let s : Fin n → Fin n := fun u => ⟨P.getD u 0, hPn _ (hmem u)⟩
  have hs : Function.Injective s := fun a b hab => Fin.ext <| (hPnd.getElem_inj_iff
    (hi := by omega) (hj := by omega)).1 (by rw [← hget a, ← hget b]; exact congrArg Fin.val hab)
  let v : Equiv.Perm (Fin n) := (Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)).symm
  have hv (k : Fin n) : P.getD (v k) 0 = k :=
    congrArg Fin.val ((Equiv.ofBijective s _).apply_symm_apply k)
  have hinj (k : Fin (n + 1)) (hk : 0 < (k : ℕ)) (u w : Fin n) (hu : held A P k u = true)
      (hw : held A P k w = true) (hfw : f.getD u 0 = f.getD w 0) : u = w := by
    obtain ⟨t, ht⟩ : ∃ t : Fin n, (k : ℕ) = t + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    rw [ht] at hu hw
    exact Fin.ext (hreg _ (hv t ▸ hmem (v t)) u (by omega) w (by omega) hu hw hfw)
  have hdec {x y : Fin n} (hxy : Relation.TransGen (Graph (toRegisterSufficiency (n, A, K, f))).Adj
      x y) : P.getD y 0 < P.getD x 0 := by
    induction hxy with
    | single h => exact hlt _ h
    | tail _ h ih => exact (hlt _ h).trans ih
  let S : Fin (n + 1) → Finset (Fin n) := fun k => Finset.univ.filter fun u => held A P k u = true
  have hS {k : Fin (n + 1)} {u : Fin n} : u ∈ S k ↔ held A P k u = true := by simp [S]
  refine ⟨⟨⟨hAnd, hA, fun x hx => (hdec hx).false, hK⟩, hfl, hfK⟩, v, S, fun k => ?_,
    Finset.eq_empty_of_forall_notMem fun u hu => ?_, fun u hu => hS.2 (held_iff.2 ?_),
    fun k => ⟨hS.2 (held_iff.2 ?_), fun u hu => ?_, fun u hu => hS.2 (held_iff.2 ?_)⟩,
    fun k hk u hu w hw => hinj k hk u w (hS.1 hu) (hS.1 hw)⟩
  · -- Distinct registers below `K`, so at most `K` vertices.
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · simp [S, held_iff, hk]
    refine (Finset.card_le_card_of_injOn (t := Finset.range K) (fun u : Fin n => f.getD u 0)
      (fun u _ => ?_) fun u hu w hw => hinj k hk u w (hS.1 hu) (hS.1 hw)).trans
        (Finset.card_range K).le
    have hu : (u : ℕ) < f.length := hfl ▸ u.isLt
    simpa [List.getElem?_eq_getElem hu] using hfK _ (List.getElem_mem hu)
  · simpa [held_iff] using hS.1 hu
  · exact ⟨hPn _ (hmem u), .inr (.inl fun e he h => hu ⟨e.1, (hA e he).1⟩ (by
      change (e.1, (u : ℕ)) ∈ A
      rwa [← h]))⟩
  · rw [hv]
    exact ⟨Nat.lt_succ_self _, .inl rfl⟩
  · simp only [Finset.mem_sdiff, hS, held_iff, Finset.mem_singleton, Fin.val_succ,
      Fin.val_castSucc] at hu ⊢
    obtain ⟨⟨hlt, hu⟩, hne⟩ := hu
    have hne' : P.getD u 0 ≠ k := fun h => hne (hs (Fin.ext (h.trans (hv k).symm)))
    refine ⟨by omega, .inr (hu.elim (fun h => absurd h (by omega)) fun h => h.imp_right ?_)⟩
    rintro ⟨e, he, h₁, h₂⟩
    exact ⟨e, he, h₁, by omega⟩
  · exact ⟨(hlt _ hu).trans_eq (hv k), .inr (.inr ⟨_, hu, rfl, (hv k).ge⟩)⟩

/-! ### Completeness -/

-- When `S 0` is empty and each step adds only its own vertex, every vertex of `S j` was computed by
-- step `j`.
private theorem held_before {n : ℕ} (v : Fin n → Fin n) (S : Fin (n + 1) → Finset (Fin n))
    (h0 : S 0 = ∅) (hstep : ∀ k : Fin n, S k.succ \ {v k} ⊆ S k.castSucc) :
    ∀ (j : ℕ) (hj : j < n + 1) (u : Fin n), u ∈ S ⟨j, hj⟩ → ∃ i : Fin n, (i : ℕ) < j ∧ v i = u
  | 0, _, u, hu => by simp [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, h0] at hu
  | j + 1, hj, u, hu => by
    by_cases hv : u = v ⟨j, by omega⟩
    · exact ⟨⟨j, by omega⟩, by simp, hv.symm⟩
    · have h := hstep ⟨j, by omega⟩ (Finset.mem_sdiff.2 ⟨hu, by simpa using hv⟩)
      obtain ⟨i, hi, hvi⟩ := held_before v S h0 hstep j (by omega) u h
      exact ⟨i, by omega, hvi⟩

-- A vertex of `S m` is in `S k` for every `k ≤ m` that is at least the step computing the vertex.
private theorem mem_of_le {n : ℕ} (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n))
    (hstep : ∀ k : Fin n, S k.succ \ {v k} ⊆ S k.castSucc) {u : Fin n} {k : ℕ}
    (hk : (v.symm u : ℕ) < k) {m : ℕ} (hkm : k ≤ m) (hm : m < n + 1) (hu : u ∈ S ⟨m, hm⟩) :
    u ∈ S ⟨k, by omega⟩ := by
  induction m, hkm using Nat.le_induction with
  | base => exact hu
  | succ m hkm ih =>
    refine ih (by omega) (hstep ⟨m, by omega⟩ (Finset.mem_sdiff.2 ⟨hu, fun h => ?_⟩))
    have := congrArg Fin.val (v.symm_apply_eq.2 (Finset.mem_singleton.1 h))
    dsimp only at this
    omega

/-- **Completeness.** A well-formed instance with a computation that uses the register assignment
has a certificate that passes the check and has encoded length at most `N (2 N + 1)`, where `N` is
the encoded length of the instance. -/
private theorem check_complete {i : FeasibleRegisterAssignmentInstance} (hw : WellFormed i)
    (hf : FeasibleRegisterAssignmentFeasible i) : ∃ P : List ℕ, check (i, P) = true ∧
      (bitEncode P).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨n, A, K, f⟩ := i
  obtain ⟨⟨hAnd, hA, -, hK⟩, hfl, hfK⟩ := hw
  obtain ⟨v, S, -, h0, hlast, hstep, hreg⟩ := hf
  dsimp only [toRegisterSufficiency] at v S h0 hlast hstep hreg hAnd hA hK hfl hfK
  let P : List ℕ := List.ofFn fun u => (v.symm u : ℕ)
  have hPl : P.length = n := List.length_ofFn
  have hP (u : Fin n) : P.getD u 0 = v.symm u := by simp [P]
  have hPn : ∀ t ∈ P, t < n := by simp [P, List.mem_ofFn]
  -- The computation holds, after step `k`, every vertex that `held` takes for step `k`.
  have hheld {k : ℕ} (hk : k < n + 1) (u : Fin n) (h : held A P k u = true) : u ∈ S ⟨k, hk⟩ := by
    rw [held_iff, hP] at h
    obtain ⟨hlt, rfl | h | ⟨e, he, h₁, h₂⟩⟩ := h
    · have := (hstep (v.symm u)).1
      rwa [Equiv.apply_symm_apply] at this
    · exact mem_of_le v S (fun k => (hstep k).2.1) hlt (Nat.le_of_lt_succ hk) (Nat.lt_succ_self n)
        (hlast u fun w hw => h _ hw rfl)
    · have h₃ := hP ⟨e.1, (hA e he).1⟩
      dsimp only at h₃
      rw [h₃] at h₂
      refine mem_of_le v S (fun k => (hstep k).2.1) hlt h₂ (by omega)
        ((hstep (v.symm ⟨e.1, (hA e he).1⟩)).2.2 u ?_)
      rw [Equiv.apply_symm_apply]
      change (e.1, (u : ℕ)) ∈ A
      rwa [← h₁]
  refine ⟨P, check_iff.2 ⟨⟨hAnd, hA, hK, hfl, hfK⟩, hPl, hPn, ?_, fun a ha => ?_,
    fun t ht u hu w hw hut hwt hfw => ?_⟩, ?_⟩
  · exact List.nodup_ofFn.2 (Fin.val_injective.comp v.symm.injective)
  · have hadj := (hstep (v.symm ⟨a.1, (hA a ha).1⟩)).2.2 ⟨a.2, (hA a ha).2⟩
      (by rw [Equiv.apply_symm_apply]; exact ha)
    obtain ⟨j, hj, hvj⟩ := held_before v S h0 (fun k => (hstep k).2.1) _ _ _ hadj
    have h₁ := hP ⟨a.1, (hA a ha).1⟩
    have h₂ := hP ⟨a.2, (hA a ha).2⟩
    rw [← hvj, Equiv.symm_apply_apply, hvj] at h₂
    dsimp only at h₁ h₂
    omega
  · have ht := hPn t ht
    exact congrArg Fin.val (hreg ⟨t + 1, by omega⟩ (Nat.succ_pos t)
      ⟨u, by omega⟩ (hheld _ ⟨u, by omega⟩ hut) ⟨w, by omega⟩ (hheld _ ⟨w, by omega⟩ hwt) hfw)
  · -- The encoding of the instance is at least as long as `n` and as the encoding of `n`.
    have hn : (bitEncode n).length ≤ (bitEncode (n, A, K, f)).length :=
      PolyRaw.length_encode_fst_le (n, A, K, f)
    have hfn : n ≤ (bitEncode (n, A, K, f)).length := by
      have := PolyRaw.length_le_encode_list f
      simp only [PolyRaw.length_encode_prod]
      omega
    refine (PolyRaw.length_encode_list_le P _ fun t ht =>
      (PolyRaw.length_encode_nat_mono (hPn t ht).le).trans hn).trans ?_
    rw [hPl]
    exact Nat.mul_le_mul_right _ hfn

/-- **FEASIBLE REGISTER ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feasibleRegisterAssignment_mem_NP :
    feasibleRegisterAssignmentDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_prod cn (polyCanonical_list cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_prod dn (polyDecodable_list dn))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ FeasibleRegisterAssignmentFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := FeasibleRegisterAssignmentInstance) x <;>
      simp [feasibleRegisterAssignmentDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment
