/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Counters
public import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Words
public import Mathlib.Computability.Reduce

/-!
# From a counter program to finitely many laws

The terminal law kills the last state. Each rule equates two state words with
arguments of the form `t^a * s^r`. On powers of `s` these laws simulate the
program. Conversely the lamp for the nonhalting table gives a model satisfying
every law under every assignment.
-/

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted

@[expose] public section

/-- The law `f = 1` is a consequence of the laws `f₁ = 1, …, fₘ = 1` (as identities): every group
satisfying the laws `fᵢ = 1` satisfies `f = 1`. Words in the variables `x₀, x₁, …` are lists of
letters `(i, b)` read through `FreeGroup.mk` (`(i, true)` is `xᵢ`, `(i, false)` is `xᵢ⁻¹`), and a
group satisfies the law `w = 1` when `φ w = 1` for every `φ : FreeGroup ℕ →* G`. -/
def IsLawConsequence (fs : List (List (ℕ × Bool))) (f : List (ℕ × Bool)) : Prop :=
  ∀ (G : Type) [Group G], (∀ w ∈ fs, ∀ φ : FreeGroup ℕ →* G, φ (FreeGroup.mk w) = 1) →
    ∀ φ : FreeGroup ℕ →* G, φ (FreeGroup.mk f) = 1

end

namespace LawModel

noncomputable section

variable (P : List Cslib.Decidability.CounterInstr)

private def atState (q : ℕ) (t : Word) : Word :=
  stateWord (P.length+1) (min q P.length) t

private def affineWord (a r : ℕ) : Word := power (letter 5) a ++ power (letter 4) r

private def transitionWord (e : Machine.Rule) : Word :=
  equation (atState P e.q (affineWord e.a e.r)) (atState P e.q' (affineWord e.a' e.r))

/-- The fixed list for `P`, comprising its terminal law and the equations of its rules. -/
public def laws : List Word :=
  atState P P.length (letter 5) :: (Machine.rules P).map (transitionWord P)

/-- The initial state word with the second shift replaced by the first raised
to the input code. Only the program length and the input enter the word. -/
@[expose] public def query (n : ℕ) : Word :=
  stateWord (P.length+1) 0 (power (letter 4) (Machine.p 0 ^ n))

variable {H : Type} [Group H]

private def runWord (x y v w s : H) (q k : ℕ) : H :=
  config (P.length+1) (min q P.length) x y v w s (s^k)

private theorem forwards (h : ∀ w ∈ laws P, ∀ φ : FreeGroup ℕ →* H, eval φ w = 1)
    (x y v w s : H) {q k : ℕ} (hk : k ≠ 0) (hd : Machine.done P q k) :
    runWord P x y v w s q k = 1 := by
  refine Machine.of_done (fun i j => runWord P x y v w s i j = 1) ?_ ?_ hk hd
  · intro i j hi
    obtain ⟨ψ, h₀, h₁, h₂, h₃, h₄, h₅⟩ := assign x y v w s (s^j)
    have eq := h _ (List.mem_cons_self ..) ψ
    simpa only [runWord, atState, eval_state, h₀, h₁, h₂, h₃, h₄, h₅, min_self,
      min_eq_right hi] using eq
  · intro e he n ih
    obtain ⟨ψ, h₀, h₁, h₂, h₃, h₄, h₅⟩ := assign x y v w s (s^n)
    have eq := h (transitionWord P e) (List.mem_cons_of_mem _ (List.mem_map_of_mem he)) ψ
    rw [transitionWord, eval_equation] at eq
    have ep (a r : ℕ) : eval ψ (affineWord a r) = s^(a*n+r) := by
      rw [affineWord, eval_append, eval_power, eval_power, h₅, h₄, ← pow_mul, ← pow_add,
        Nat.mul_comm n a]
    simp only [atState, eval_state, h₀, h₁, h₂, h₃, h₄, ep] at eq
    exact eq.trans ih

private theorem of_exit (n : ℕ) (hd : Machine.done P 0 (Machine.p 0 ^ n)) :
    IsLawConsequence (laws P) (query P n) := by
  intro H _ h φ
  change eval φ (query P n) = 1
  rw [query, eval_state, eval_power]
  have hp : Machine.p 0 ≠ 0 := (Nat.prime_nth_prime 0).ne_zero
  simpa only [runWord, Nat.zero_min] using
    forwards P h (eval φ (letter 0)) (eval φ (letter 1)) (eval φ (letter 2))
      (eval φ (letter 3)) (eval φ (letter 4)) (pow_ne_zero _ hp) hd

private theorem to_exit (n : ℕ) (hc : IsLawConsequence (laws P) (query P n)) :
    Machine.done P 0 (Machine.p 0 ^ n) := by
  obtain ⟨l, hmodel, x, y, v, w, s, read⟩ :=
    realize (P.length+1) (Machine.nonhalting P) (Machine.supported P)
  have h : ∀ u ∈ laws P, ∀ φ : FreeGroup ℕ →* G l, eval φ u = 1 := by
    intro u hu φ
    obtain ⟨z, response, hzero, hread⟩ := hmodel (eval φ (letter 0)) (eval φ (letter 1))
      (eval φ (letter 2)) (eval φ (letter 3)) (eval φ (letter 4)) (eval φ (letter 5))
    have aux (q a r : ℕ) : eval φ (atState P q (affineWord a r)) =
        response (Machine.nonhalting P q (a*z+r)) := by
      rw [atState, eval_state, affineWord, eval_append, eval_power, eval_power,
        hread _ (by omega), Machine.clip]
    rcases List.mem_cons.mp hu with rfl | hu
    · have ht := hread P.length (by omega) 1 0
      rw [Machine.terminal le_rfl, hzero, pow_one, pow_zero, mul_one] at ht
      rw [atState, eval_state, min_self]
      exact ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      rw [transitionWord, eval_equation, aux, aux, Machine.transition he]
  let k := Machine.p 0 ^ n
  obtain ⟨φ, h₀, h₁, h₂, h₃, h₄, -⟩ := assign x y v w s s
  have he : eval φ (query P n) = 1 := hc (G l) h φ
  rw [query, eval_state, eval_power, h₀, h₁, h₂, h₃, h₄] at he
  have hz := read 0 (by omega) k
  rw [show config (P.length+1) 0 x y v w s (s^k) = 1 from he] at hz
  change (0 : F) = Machine.nonhalting P 0 k at hz
  by_contra hd
  have hk : 0 < k := pow_pos (Nat.prime_nth_prime 0).pos n
  rw [Machine.nonhalting, ite_eq_left ⟨by omega, by rw [Int.toNat_natCast]; exact hd⟩] at hz
  exact zero_ne_one hz

/-- For each program and input, the query follows from that program's fixed
laws exactly when the program exits on the initial prime-power code. -/
public theorem consequence_iff (n : ℕ) :
    IsLawConsequence (laws P) (query P n) ↔ Machine.done P 0 (Machine.p 0 ^ n) :=
  ⟨to_exit P n, of_exit P n⟩

/-! ## Effectivity of the query -/

variable {u v : ℕ → Word}

private theorem pr_power (hu : Primrec u) {m : ℕ → ℕ} (hm : Primrec m) :
    Primrec fun n => power (u n) (m n) := by
  have step : Primrec₂ fun (n : ℕ) (p : ℕ × List Word) => u n :: p.2 :=
    (Primrec.list_cons.comp (hu.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂
  apply Primrec.list_flatten.comp
  refine (Primrec.nat_rec' hm (Primrec.const ([] : List Word)) step).of_eq ?_
  intro n
  change Nat.rec ([] : List Word) (fun _ l => u n :: l) (m n) = List.replicate (m n) (u n)
  induction m n with
  | zero => rfl
  | succ k ih => exact congrArg (u n :: ·) ih

private theorem pr_inv (hu : Primrec u) : Primrec fun n => FreeGroup.invRev (u n) :=
  Primrec.list_reverse.comp (Primrec.list_map hu
    ((Primrec.fst.pair (Primrec.not.comp Primrec.snd)).comp₂ Primrec₂.right))

private theorem pr_bracket (hu : Primrec u) (hv : Primrec v) :
    Primrec fun n => bracket (u n) (v n) :=
  Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp hu hv) (pr_inv hu)) (pr_inv hv)

private theorem pr_pulse (s : Word) (hv : Primrec v) :
    Primrec fun n => pulseWord s (v n) := by
  have h := pr_bracket (Primrec.const s)
    (pr_bracket hv (Primrec.const (bracket (letter 2) (letter 3))))
  exact pr_bracket (Primrec.const _)
    (Primrec.list_append.comp (Primrec.list_append.comp h (Primrec.const _)) (pr_inv h))

private theorem pr_mixed (s : Word) (hv : Primrec v) :
    Primrec fun n => mixedWord s (v n) := by
  have h := pr_power hv (Primrec.const 3)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (pr_pulse s hv) (pr_pulse s h))
      (pr_pulse (power s 3) hv)) (pr_pulse (power s 3) h)

/-- For each fixed counter program the query on natural inputs is primitive recursive. -/
public theorem query_primrec : Primrec (query P) := by
  have hp := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const (Machine.p 0)) Primrec.id
  exact pr_mixed (power (letter 4) 5) (Primrec.list_append.comp
    (Primrec.const (power (letter 4) (1+30*0)))
    (pr_power (pr_power (Primrec.const (letter 4)) hp) (Primrec.const (30*(P.length+1)))))

end

end LawModel

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted
