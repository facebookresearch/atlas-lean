/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.FactorBounds
import MathlibExt.NumberTheory.PrimitiveSumSieve
import Mathlib.Data.Nat.Factors

/-!
# Enumeration below the primitive pair sieve bounds

The first search branches on including the next available prime in an increasing list.
The second branches on whether that prime occurs again in the residual factorization.
Both searches distinguish a proved cutoff from insufficient input. Each leaf records
the field size together with the list used to reach it.
-/

namespace MetaMathlibExt.PrimitivePairs

/-- A finite search with explicit failure for insufficient fuel or missing primes. -/
public inductive Cases where
  | done
  | fail
  | leaf (q : ℕ) (ps : List ℕ)
  | fork (left right : Cases)

/-- A search has no failed branches and each leaf satisfies the given predicate. -/
@[expose] public def Cases.All (P : ℕ → List ℕ → Prop) : Cases → Prop
  | .done => True
  | .fail => False
  | .leaf q ps => P q ps
  | .fork a b => a.All P ∧ b.All P

/-- With a fuel limit, enumerate multiples of `n` up to `b` using extra factors from
`pool`. Each leaf records the multiple plus one and the original list `ps`. -/
@[expose] public def multiples (ps : List ℕ) (b : ℕ) : ℕ → ℕ → List ℕ → Cases
  | 0, _, _ => .fail
  | fuel + 1, n, pool =>
    if b < n then .done else
      match pool with
      | [] => .leaf (n + 1) ps
      | p :: tail => .fork (multiples ps b fuel n tail)
          (multiples ps b fuel (n * p) (p :: tail))

/-- Extend `pre` by `k` entries from the supplied table, trying inclusion before exclusion.
An incomplete lower tuple or an exhausted table gives a failure. For a full tuple with
a nonempty table, search its multiples with fuel 40. -/
@[expose] public def search (pre : List ℕ) (k : ℕ) : List ℕ → Cases
  | [] => .fail
  | p :: tail =>
    if k = 0 then multiples pre (sizeLimit pre) 40 pre.prod pre else
    let rest := (p :: tail).take k
    let lower := pre ++ rest
    if rest.length < k then .fail else
    if sizeLimit lower < lower.prod then .done else
    .fork (search (pre ++ [p]) (k - 1) tail) (search pre k tail)

variable {P : ℕ → List ℕ → Prop}

private lemma extra {ps : List ℕ} {b fuel n m : ℕ} {pool : List ℕ}
    (hc : (multiples ps b fuel n pool).All P) (hm : 0 < m) (hl : n * m ≤ b)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ pool) : P (n * m + 1) ps := by
  induction fuel generalizing n m pool with
  | zero => exact False.elim hc
  | succ fuel ih =>
    have hn := (Nat.le_mul_of_pos_right n hm).trans hl
    rw [multiples.eq_def] at hc
    simp only [ite_eq_right (not_lt.mpr hn)] at hc
    cases pool with
    | nil =>
      have he : m = 1 := by
        by_contra h
        obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd h
        exact List.not_mem_nil (hp p hpr hd)
      rw [he, mul_one]
      exact hc
    | cons p tail =>
      change (multiples ps b fuel n tail).All P ∧
        (multiples ps b fuel (n * p) (p :: tail)).All P at hc
      by_cases hd : p ∣ m
      · obtain ⟨r, rfl⟩ := hd
        rw [← mul_assoc] at hl ⊢
        exact ih hc.2 (Nat.pos_of_mul_pos_left hm) hl fun a ha h =>
          hp a ha (dvd_mul_of_dvd_right h _)
      · apply ih hc.1 hm hl
        intro q hq hdiv
        exact (List.mem_cons.mp (hp q hq hdiv)).resolve_left fun h => hd (h ▸ hdiv)

-- Primes beyond the end of the table are allowed in the unknown list.
private def Covered (actual pool : List ℕ) : Prop :=
  ∀ a ∈ actual, a ∈ pool ∨ ∀ b ∈ pool, b < a

private lemma head_le {a p : ℕ} {as ps : List ℕ}
    (hs : (p :: ps).Pairwise (· < ·)) (hc : Covered (a :: as) (p :: ps)) : p ≤ a := by
  rcases hc a (by simp) with h | h
  · rcases List.mem_cons.mp h with rfl | ha
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hs).1 a ha).le
  · exact (h p (by simp)).le

private lemma drop_head {a p : ℕ} {as ps : List ℕ}
    (hs : (a :: as).Pairwise (· < ·)) (hl : p ≤ a)
    (hc : Covered (a :: as) (p :: ps)) : Covered as ps := by
  intro x hx
  rcases hc x (by simp [hx]) with h | h
  · exact .inl ((List.mem_cons.mp h).resolve_left
      (hl.trans_lt ((List.pairwise_cons.mp hs).1 x hx)).ne')
  · exact .inr fun y hy => h y (by simp [hy])

private lemma take_lower {as ps : List ℕ} (hs : as.Pairwise (· < ·))
    (ht : ps.Pairwise (· < ·)) (hc : Covered as ps) (hn : as.length ≤ ps.length) :
    List.Forall₂ (· ≤ ·) (ps.take as.length) as := by
  induction as generalizing ps with
  | nil => simp
  | cons a as ih =>
    cases ps with
    | nil => simp at hn
    | cons p ps =>
      have hl := head_le ht hc
      exact .cons hl (ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2
        (drop_head hs hl hc) (by simpa using hn))

private lemma coverage {ps : List ℕ} (ht : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, 0 < p)
    {pre as : List ℕ} (hs : as.Pairwise (· < ·)) (hc : Covered as ps)
    (ha : (search pre as.length ps).All P) (hpre : ∀ p ∈ pre, 0 < p)
    {n : ℕ} (hn : 0 < n) (hdiv : (pre ++ as).prod ∣ n)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ pre ++ as)
    (hb : ∀ l, List.Forall₂ (· ≤ ·) l (pre ++ as) → (∀ p ∈ l, 0 < p) → n ≤ sizeLimit l) :
    P (n + 1) (pre ++ as) := by
  induction ps generalizing pre as with
  | nil => exact False.elim ha
  | cons p ps ih =>
    cases as with
    | nil =>
      simp only [List.append_nil] at hdiv hb hfac ⊢
      rw [List.length_nil, search, ite_eq_left rfl] at ha
      obtain ⟨m, hm⟩ := hdiv
      have hl := hb pre (List.forall₂_refl _) hpre
      rw [hm] at hn hl ⊢
      exact extra ha (Nat.pos_of_mul_pos_left hn) hl fun r hr hd =>
        hfac r hr (hm ▸ dvd_mul_of_dvd_right hd _)
    | cons a as =>
      rw [search, ite_eq_right (by simp)] at ha
      dsimp only at ha
      split at ha
      · exact False.elim ha
      rename_i hlen
      have hl := head_le ht hc
      have ht' := (List.pairwise_cons.mp ht).2
      have hp' : ∀ x ∈ ps, 0 < x := fun x h => hp x (by simp [h])
      split at ha
      · rename_i hcut
        have he := List.rel_append (List.forall₂_refl pre) (take_lower hs ht hc (by
          rw [List.length_take] at hlen
          omega))
        have hlow := hb _ he (by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hpre x h
          · exact hp x (List.mem_of_mem_take h))
        exact False.elim ((not_lt.mpr ((he.prod_le_prod.trans (Nat.le_of_dvd hn hdiv)).trans
          hlow)) hcut)
      rw [Cases.All] at ha
      by_cases he : p = a
      · subst a
        have htaken := ha.1
        rw [List.length_cons, Nat.add_sub_cancel] at htaken
        rw [show pre ++ p :: as = (pre ++ [p]) ++ as by simp] at hdiv hfac hb ⊢
        exact ih ht' hp' (List.pairwise_cons.mp hs).2 (drop_head hs hl hc) htaken
          (by
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hpre x h
            · obtain rfl := List.mem_singleton.mp h
              exact hp _ (by simp)) hdiv hfac hb
      · have hc' : Covered (a :: as) ps := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases hc x (by simp) with h | h
            · exact .inl ((List.mem_cons.mp h).resolve_left (Ne.symm he))
            · exact .inr fun y hy => h y (by simp [hy])
          · exact drop_head hs hl hc x hx
        exact ih ht' hp' hs hc' ha.2 hpre hdiv hfac hb

/-- Let `F : Type` be a field of size `Q ≥ 4` without a primitive pair. Suppose a
strictly increasing list of positive integers contains every prime up to its last entry.
If the searches for lengths 1 through 15 all succeed and satisfy `P` at every leaf, then
`P` holds for `Q` and the sorted list of distinct prime divisors of `Q - 1`. -/
public theorem search_sound {F : Type} [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (hbad : ¬ ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1))
    {ps : List ℕ} (ht : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, 0 < p)
    (hc : ∀ p : ℕ, p.Prime → p ∈ ps ∨ ∀ b ∈ ps, b < p)
    (ha : ∀ k : ℕ, 1 ≤ k → k ≤ 15 → (search [] k ps).All P) :
    P (Fintype.card F) ((Fintype.card F - 1).primeFactors.sort) := by
  let n := Fintype.card F - 1
  let a := n.primeFactors.sort
  have hn : 1 < n := by unfold n; omega
  have hne : 1 ≤ n.primeFactors.card := by
    obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩⟩
  have hw : n.primeFactors.card ≤ 15 := by
    simpa [n] using card_primeFactors_le_fifteen_of_not_mem_primitiveSum
      (Nat.coprime_one_right (Fintype.card F)) (fun H => hbad (H F (pow_one _).symm))
  have he : a.toFinset = n.primeFactors := Finset.sort_toFinset _ _
  have hd : a.Nodup := Finset.sort_nodup _ _
  have hs : a.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have ha' := ha n.primeFactors.card hne hw
  rw [← Finset.length_sort (· ≤ ·)] at ha'
  suffices P (n + 1) ([] ++ a) by
    simpa [n, a, Nat.sub_add_cancel (show 1 ≤ Fintype.card F by omega)]
  apply coverage ht hp hs _ ha' (by simp) (by omega : 0 < n)
  · have heq := List.prod_toFinset id hd
    rw [he] at heq
    simp only [List.map_id] at heq
    rw [List.nil_append, ← heq]
    exact Nat.prod_primeFactors_dvd n
  · intro p hp hd
    exact List.mem_toFinset.mp (he.symm ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
  · intro l hl hlp
    exact (Nat.sub_le _ 1).trans (card_le_sizeLimit hq hbad hl hlp hd he)
  · intro p h
    exact hc p (Nat.prime_of_mem_primeFactors (he ▸ List.mem_toFinset.mpr h))

/-- Consume one certificate per leaf in depth-first order, testing it against the
size and list computed by the search. Return unused certificates on success. -/
@[expose] public def Cases.run {α : Type} (test : ℕ → List ℕ → α → Bool) :
    Cases → List α → Option (List α)
  | .fail, _ => none
  | .done, w => some w
  | .fork a b, w => (a.run test w).bind (b.run test)
  | .leaf _ _, [] => none
  | .leaf n ps, w :: ws => if test n ps w then some ws else none

/-- For certificates of type `α : Type`, assume acceptance at a size and prime list
implies `P` there. A successful run, possibly with leftover certificates, gives `P` at
every leaf and rules out failed branches. -/
public lemma Cases.all_of_run {α : Type} {test : ℕ → List ℕ → α → Bool}
    (ht : ∀ q ps c, test q ps c = true → P q ps) {t : Cases} {w rest : List α}
    (h : t.run test w = some rest) : t.All P := by
  induction t generalizing w rest with
  | fail => simp [run] at h
  | done => trivial
  | fork a b ia ib =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hv⟩ := h
    exact ⟨ia hu, ib hv⟩
  | leaf q ps =>
    cases w with
    | nil => simp [run] at h
    | cons c w =>
      rw [run] at h
      split at h
      · exact ht q ps c (by assumption)
      · contradiction

end MetaMathlibExt.PrimitivePairs
