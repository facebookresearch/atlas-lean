/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle

/-!
# Offline dictionary attack against hashed passwords

Let `W` be a type of passwords and `V` a type of hash values with decidable equality, and let
`D = [w₁, …, wₙ]` be a dictionary: a list of candidate passwords in `W`. Given a hash value `v : V`,
the offline dictionary attack `attack D v` is an oracle algorithm, an
`Framework.OracleComp W V (Option W)`, with oracle access to a hash function `H : W → V`: it
queries `H` at `w₁, w₂, …`, in this order, and stops at the first `wᵢ` with `H wᵢ = v`, returning
`some wᵢ`; when there is none, it returns `none` after querying `H` at every word of `D`.

`attack_spec` (Menezes, van Oorschot and Vanstone, §10.2.2(ii)–(iii)):

* for every `H : W → V` and `v : V`, the attack returns `some w` for the first word `w` of `D` with
  `H w = v`, or `none` when there is none (`List.find?`), and it queries `H` at the words of `D` in
  order, up to and including that word, or at all of `D` when there is none;
* for every `v : V`, the attack makes at most `n = |D|` oracle queries along every path, whatever
  the answers (`Framework.FreeM.IsQueryBounded`), so it evaluates `H` at most `|D|` times;
* for every `H : W → V` and every password `pw` in `D`, given `v = H pw` the attack returns a
  password `w` with `H w = H pw`, possibly `pw` itself;
* for every distribution `μ` on `W` (a `PMF W`) and every `H : W → V`, if the password `pw` is drawn
  from `μ`, the attack given `H pw` succeeds, that is, returns a password with the same hash as
  `pw`, with probability at least `μ(D)`, the probability that `pw` is a word of `D`.

The last two clauses hold because the true password is in `D`, so the search stops at or before
it. The probability can exceed `μ(D)`, since the attack also succeeds on a password outside `D`
that has the same hash as a word of `D`: it succeeds on `pw` exactly when some word of `D` has the
hash of `pw` (`exists_run_attack_eq_some_iff`). As in the Framework's cost model for oracle
algorithms, only the evaluations of `H` are counted; the comparisons with `v` are free.

## References

* A. J. Menezes, P. C. van Oorschot and S. A. Vanstone, *Handbook of Applied Cryptography*,
  CRC Press, 1996, §10.2.2(ii)–(iii).
-/

@[expose] public section

namespace Cslib.Crypto.OfflineDictionaryAttack

open Cslib.Crypto.Framework

variable {W V : Type*} [DecidableEq V]

-- The offline dictionary attack on the hash value `v`: query the oracle at the words of the
-- dictionary, in order, and stop at the first word whose hash is `v`; `none` if there is none.
def attack : List W → V → OracleComp W V (Option W)
  | [], _ => .pure none
  | w :: D, v => OracleComp.query w fun t => if t = v then .pure (some w) else attack D v

-- The attack returns the first word of the dictionary whose hash is `v`.
theorem run_attack (H : W → V) (v : V) :
    ∀ D : List W, (attack D v).run H = D.find? fun w => H w = v
  | [] => rfl
  | w :: D => by
    change OracleComp.run H (if H w = v then .pure (some w) else attack D v) = _
    by_cases h : H w = v
    · rw [ite_eq_left h, List.find?_cons_of_pos (by simpa using h)]
      rfl
    · rw [ite_eq_right h, List.find?_cons_of_neg (by simpa using h)]
      exact run_attack H v D

-- The attack queries the words of the dictionary in order, up to and including the first word
-- whose hash is `v`, or all of them when there is none.
theorem queries_attack (H : W → V) (v : V) :
    ∀ D : List W, (attack D v).queries H = D.take (D.findIdx (fun w => H w = v) + 1)
  | [] => rfl
  | w :: D => by
    change w :: OracleComp.queries H (if H w = v then .pure (some w) else attack D v) = _
    by_cases h : H w = v
    · rw [ite_eq_left h, List.findIdx_cons]
      simp [h, OracleComp.queries]
    · rw [ite_eq_right h, List.findIdx_cons, queries_attack H v D]
      simp [h]

-- The attack makes at most `|D|` queries along every path, whatever the oracle answers.
theorem isQueryBounded_attack (v : V) :
    ∀ D : List W, FreeM.IsQueryBounded D.length (attack D v)
  | [] => FreeM.isQueryBounded_pure 0 none
  | w :: D => FreeM.isQueryBounded_liftBind fun t => by
    by_cases h : t = v
    · rw [ite_eq_left h]
      exact FreeM.isQueryBounded_pure _ _
    · rw [ite_eq_right h]
      exact isQueryBounded_attack v D

-- The attack succeeds on the password `pw`, that is, given `H pw` it returns a password with the
-- same hash as `pw`, exactly when some word of the dictionary has the hash of `pw`.
theorem exists_run_attack_eq_some_iff (H : W → V) (D : List W) (pw : W) :
    (∃ w, (attack D (H pw)).run H = some w ∧ H w = H pw) ↔ ∃ w ∈ D, H w = H pw := by
  rw [run_attack]
  constructor
  · rintro ⟨w, hw, hH⟩
    exact ⟨w, List.mem_of_find?_eq_some hw, hH⟩
  · rintro ⟨w', hw', hH'⟩
    have hs : (D.find? fun w => H w = H pw).isSome :=
      List.find?_isSome.2 ⟨w', hw', by simpa using hH'⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨w, hw, by simpa using List.find?_some hw⟩

/-- **Offline dictionary attack against hashed passwords.** Let `W` be a type of passwords, `V` a
type of hash values with decidable equality, and `D = [w₁, …, wₙ]` a list of candidate passwords
in `W`. Given `v : V` and oracle access to a hash function `H : W → V`, the attack `attack D v`
(an `OracleComp W V (Option W)`) queries `H` at `w₁, w₂, …`, in this order, and stops at the first
`wᵢ` with `H wᵢ = v`, returning `some wᵢ`; when there is none, it returns `none` after querying `H`
at every word of `D`. Then:

* for every `H : W → V` and `v : V`, the attack returns `some w` for the first word `w` of `D` with
  `H w = v`, or `none` when there is none (`List.find?`), and it queries `H` at the words of `D` in
  order, up to and including that word, or at all of `D` when there is none;
* for every `v : V`, the attack makes at most `n` oracle queries along every path, whatever the
  answers (`FreeM.IsQueryBounded`), so it evaluates `H` at most `n = |D|` times;
* for every `H : W → V` and every `pw` in `D`, given `v = H pw` the attack returns a password `w`
  with `H w = H pw`, possibly `pw` itself;
* for every distribution `μ` on `W` (a `PMF W`) and every `H : W → V`, if the password `pw` is
  drawn from `μ`, the attack given `H pw` succeeds, that is, returns a password with the same hash
  as `pw`, with probability at least `μ(D)`, the probability that `pw` is a word of `D`.

Source: A. J. Menezes, P. C. van Oorschot and S. A. Vanstone, *Handbook of Applied Cryptography*,
CRC Press, 1996, §10.2.2(ii)–(iii). -/
theorem attack_spec (D : List W) :
    (∀ (H : W → V) (v : V), (attack D v).run H = D.find? (fun w => H w = v) ∧
      (attack D v).queries H = D.take (D.findIdx (fun w => H w = v) + 1)) ∧
    (∀ v : V, FreeM.IsQueryBounded D.length (attack D v)) ∧
    (∀ (H : W → V), ∀ pw ∈ D, ∃ w, (attack D (H pw)).run H = some w ∧ H w = H pw) ∧
    (∀ (μ : PMF W) (H : W → V), μ.toOuterMeasure {pw | pw ∈ D} ≤
      μ.toOuterMeasure {pw | ∃ w, (attack D (H pw)).run H = some w ∧ H w = H pw}) :=
  ⟨fun H v => ⟨run_attack H v D, queries_attack H v D⟩, fun v => isQueryBounded_attack v D,
    fun H pw hpw => (exists_run_attack_eq_some_iff H D pw).2 ⟨pw, hpw, rfl⟩,
    fun μ H => μ.toOuterMeasure_mono fun pw hpw =>
      (exists_run_attack_eq_some_iff H D pw).2 ⟨pw, hpw.1, rfl⟩⟩

end Cslib.Crypto.OfflineDictionaryAttack
