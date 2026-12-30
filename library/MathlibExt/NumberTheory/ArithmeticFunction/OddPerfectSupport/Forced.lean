/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Transitions
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.HintTable

/-!
# Forcing unlisted primes

Each table entry for a fixed power forces a visible prime. Stripping
all listed bases and two from a geometric sum also detects when some
unlisted prime is necessary, even if no particular divisor is named.
A large residual may have an omitted Euler factor, so in that case we
only use residuals below the omission threshold.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Prime divisors supplied by the table for a fixed term. -/
def forcedBy (t : Term) := if t.fixed then hints t.p t.k else []

/-- Find one forced prime which is still absent. -/
def forced (ts : List Term) : Option ℕ :=
  (ts.flatMap forcedBy).find? fun q => !(bases ts).contains q

/-- Return the residual of a fixed sum when it requires an unlisted,
visible prime. One and large possibly omitted factors give no condition. -/
def residual (o : Bool) (L : ℕ) (t : Term) : Option ℕ :=
  if t.fixed then
    let g := geom t.p t.k
    let a := strip L g g
    if 1 < a && (!o || a < cutoff) then some a else none
  else none

/-- Residual obligations for a partial factorization. -/
def needs (o : Bool) (ts : List Term) :=
  ts.filterMap (residual o (2 * (bases ts).prod))

variable {N E lo p : ℕ} {o : Bool} {ts : List Term} {t : Term}

namespace Fits

variable (h : Fits N E o ts lo)
include h

private theorem of_divisor (ht : t ∈ ts) (he : t.fixed = true) (hp : p.Prime)
    (hd : p ∣ geom t.p t.k) (hn : p ≠ 2) (hl : o = true → p < cutoff) :
    p ∈ visible N E o := by
  have hv := h.valid t ht
  have hs := supported_of_dvd h.cand.perfect
    (geom_dvd_double h.cand.perfect (visible_sub _ _ _ hv.mem))
  rw [hv.eqn he] at hd
  have hm := (hs _ hp hd).resolve_left hn
  cases o
  · exact hm
  exact Finset.mem_erase.mpr ⟨((hl rfl).trans_le (h.large rfl)).ne, hm⟩

/-- A missing table divisor for a fixed term is a remaining visible prime. -/
theorem forced_mem (he : forced ts = some p) : p ∈ rest N E o ts := by
  have ha := List.find?_some he
  have hb := List.mem_of_find?_eq_some he
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hb
  unfold forcedBy at hm
  split at hm
  · rename_i hx
    obtain ⟨hp, hl, hu, hd⟩ := hints_spec hm
    refine Finset.mem_sdiff.mpr ⟨h.of_divisor ht hx hp hd (by omega) (fun _ => hu), ?_⟩
    simpa using ha
  simp at hm

/-- A missing table divisor can be added without changing the bound
on the other unlisted primes. -/
theorem add_forced (he : forced ts = some p) : Fits N E o (addBase ts p) lo :=
  h.add (h.forced_mem he) h.lower fun q hq _ => h.unlisted q hq

/-- Every residual obligation exceeds one and has a remaining prime divisor. -/
theorem need {a : ℕ} (ha : a ∈ needs o ts) : 1 < a ∧ ∃ p ∈ rest N E o ts, p ∣ a := by
  obtain ⟨t, ht, hx⟩ := List.mem_filterMap.mp ha
  unfold residual at hx
  split at hx
  · rename_i he
    dsimp only at hx
    split at hx
    · rename_i hu
      obtain rfl := Option.some.inj hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hu
      obtain ⟨p, hp, hd, hn, hm, hdiv⟩ := outside (ne_of_gt hu.1)
      refine ⟨hu.1, p, Finset.mem_sdiff.mpr ⟨h.of_divisor ht he hp hd hn ?_,
        by simpa using hm⟩, hdiv⟩
      intro ho
      exact (Nat.le_of_dvd (by omega) hdiv).trans_lt (hu.2.resolve_left (by simp [ho]))
    contradiction
  contradiction

/-- With any residual obligation, at least one place remains and
the residual is at least the current lower endpoint. -/
theorem needs_pass :
    (needs o ts).all (fun a => ts.length < capacity o && lo ≤ a) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨ha₁, p, hp, hd⟩ := h.need ha
  have hl := h.unlisted p hp
  have hr := h.slots
  have := Finset.card_pos.mpr (show (rest N E o ts).Nonempty from ⟨p, hp⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, hl.trans (Nat.le_of_dvd (by omega) hd)⟩

/-- With one remaining place, an unlisted prime must divide
every required residual. -/
theorem divides_all (hp : p ∈ rest N E o ts) (hr : capacity o - ts.length = 1) :
    (needs o ts).all (fun a => p ∣ a) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨_, q, hq, hd⟩ := h.need ha
  obtain rfl := Finset.card_le_one_iff.mp (h.slots.trans hr.le) hp hq
  exact decide_eq_true hd

end Fits

end MetaMathlibExt.OddPerfectSupport
