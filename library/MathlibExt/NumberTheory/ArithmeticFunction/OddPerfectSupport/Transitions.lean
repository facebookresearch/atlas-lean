/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SearchModel

/-!
# Transitions for open exponents and new bases

An open term gives two exhaustive alternatives at its adjusted lower
bound. When a new prime is forced, the lower bound for other primes
can stay put. When the least remaining prime is enumerated, that
lower bound can be raised past it.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Add a base with open exponent starting at one. -/
def addBase (ts : List Term) (p : ℕ) := (⟨p, 1, false⟩ : Term) :: ts

/-- Replace the exponent information at a single base. -/
def update (ts : List Term) (p k : ℕ) (fixed : Bool) :=
  ts.map fun t => if t.p == p then { t with k, fixed } else t

/-- The first exponent considered when splitting an open term. -/
def pivot (s : Bool) (t : Term) := raise s t.p t.k

/-- Prefer to settle terms whose next power is smallest. -/
def scale (s : Bool) (t : Term) := t.p ^ (pivot s t + 1)

/-- Select an open term other than five, using a fixed sentinel if
there is no such term. -/
def choice (s : Bool) : List Term → Term
  | [] => ⟨0, 0, true⟩
  | t :: ts =>
    let u := choice s ts
    if t.fixed || t.p == 5 then u
    else if u.fixed || scale s t < scale s u then t else u

variable {N E lo p q k : ℕ} {o s b : Bool} {ts : List Term} {t : Term}

/-- Whenever `choice` returns an open term, it comes from the list. -/
theorem choice_mem (h : (choice s ts).fixed = false) : choice s ts ∈ ts := by
  induction ts with
  | nil => simp [choice] at h
  | cons t ts ih =>
    rw [choice] at h ⊢
    split_ifs at h ⊢ <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ (ih h)

/-- Changing exponent information preserves the list of bases. -/
theorem bases_update (ts : List Term) (p k : ℕ) (b : Bool) :
    bases (update ts p k b) = bases ts := by
  unfold bases update
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split <;> rfl

namespace Fits

variable (h : Fits N E o ts lo)
include h

/-- An unlisted visible prime can be added with any new lower bound
above five valid for all the other unlisted visible primes. -/
theorem add (hp : p ∈ rest N E o ts) {lo' : ℕ} (hl : 5 < lo')
    (hu : ∀ q ∈ rest N E o ts, q ≠ p → lo' ≤ q) :
    Fits N E o (addBase ts p) lo' := by
  obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hp
  refine ⟨h.cand, h.large, ?_, ?_, hl, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun he => hn (List.mem_toFinset.mpr he), h.distinct⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨ha, hd, hne⟩ := Nat.mem_primeFactors.mp (visible_sub _ _ _ hv)
      exact ⟨hv, Nat.one_pos, ha.factorization_pos_of_dvd hne hd, by simp⟩
    exact h.valid _ ht
  intro q hq
  obtain ⟨hm, he⟩ := Finset.mem_sdiff.mp hq
  change q ∉ (p :: bases ts).toFinset at he
  rw [List.toFinset_cons, Finset.mem_insert, not_or] at he
  exact hu q (Finset.mem_sdiff.mpr ⟨hm, he.2⟩) he.1

/-- If the least unlisted prime is chosen, every prime still unlisted
is at least its successor. -/
theorem add_min (hp : p ∈ rest N E o ts) (hm : ∀ q ∈ rest N E o ts, p ≤ q) :
    Fits N E o (addBase ts p) (p + 1) :=
  h.add hp (by have := h.lower.trans_le (h.unlisted p hp); omega)
    (fun q hq hn => lt_of_le_of_ne (hm q hq) hn.symm)

/-- Updating an existing exponent with valid information preserves
consistency and the lower bound on unlisted prime divisors. -/
theorem change (hk : 0 < k) (hle : k ≤ N.factorization p)
    (hb : b = true → k = N.factorization p) :
    Fits N E o (update ts p k b) lo := by
  refine ⟨h.cand, h.large, by rw [bases_update]; exact h.distinct, ?_, h.lower, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have hv := h.valid t ht
    split
    · rename_i e
      obtain rfl := beq_iff_eq.mp e
      exact ⟨hv.mem, hk, hle, hb⟩
    exact hv
  unfold rest
  rw [bases_update]
  exact h.unlisted

/-- Either the adjusted lower bound on an open term is exact or
the lower bound can be incremented. -/
theorem fork (ht : t ∈ ts) (he : t.fixed = false) :
    let k := pivot (locked o ts) t
    Fits N E o (update ts t.p k true) lo ∨ Fits N E o (update ts t.p (k + 1) false) lo := by
  have hk := h.raised ht he
  rcases hk.eq_or_lt with e | e
  · exact Or.inl (h.change ((h.valid t ht).pos.trans_le (le_raise ..)) hk (fun _ => e))
  exact Or.inr (h.change (Nat.succ_pos _) e (by simp))

end Fits

end MetaMathlibExt.OddPerfectSupport
