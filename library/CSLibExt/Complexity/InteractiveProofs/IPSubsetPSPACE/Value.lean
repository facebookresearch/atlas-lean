/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.OptimalProver

/-!
# The optimal value in consistency form

The optimal value `optValList` of the interactive-proof game carries, at each transcript, the
list of coin strings consistent with the transcript. A space-bounded evaluation cannot store that
list. This file restates the value so that it only needs the predicate "the coin string $w$ is
consistent with the transcript", which can be checked again for each coin string by replaying the
verifier's messages (`consP`): a coin string is consistent with a transcript of message–reply
pairs when the verifier, on that coin string and every prefix of the transcript, sends the next
message of the transcript. The coin strings and the messages are enumerated in the orders of the
recursive enumerations `enumC` and `enumLE`, which a register program follows.

## Main definitions

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.consP`: consistency of a coin string.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.optC`: the value in consistency form.

## Main results

- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.optC_eq_optValList`: the two forms agree.
- `Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE.exists_optC_spec_of_mem_IP`: a language in
  `IP` is decided by comparing `3 * optC … [] r` with `2 * 2 ^ s`.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes Cslib.Complexity.InteractiveProofs

/-! ### Enumerations -/

-- **Coin strings in recursive order.** `enumC 0 σ = [σ]` and `enumC (d + 1) σ = enumC d (false ::
-- σ) ++ enumC d (true :: σ)`: the strings $u ++ σ$ with $|u| = d$.
def enumC : ℕ → List Bool → List (List Bool)
  | 0, σ => [σ]
  | d + 1, σ => enumC d (false :: σ) ++ enumC d (true :: σ)

-- **Short strings in recursive order.** `enumLE 0 σ = [σ]` and `enumLE (d + 1) σ = σ :: (enumLE d
-- (false :: σ) ++ enumLE d (true :: σ))`: the strings $u ++ σ$ with $|u| \le d$.
def enumLE : ℕ → List Bool → List (List Bool)
  | 0, σ => [σ]
  | d + 1, σ => σ :: (enumLE d (false :: σ) ++ enumLE d (true :: σ))

-- **Members of the coin enumeration.** $w \in$ `enumC d σ` exactly when $w = u ++ σ$ for some $u$
-- of length $d$.
theorem mem_enumC : ∀ (d : ℕ) (σ w : List Bool), w ∈ enumC d σ ↔ ∃ u, u.length = d ∧ w = u ++ σ
  | 0, σ, w => by simp [enumC]
  | d + 1, σ, w => by
    simp only [enumC, List.mem_append, mem_enumC d]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨u ++ [false], by simp [hu], by simp⟩
      · exact ⟨u ++ [true], by simp [hu], by simp⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, b, rfl⟩ : ∃ v b, u = v ++ [b] := by
        rcases List.eq_nil_or_concat u with h | ⟨v, b, h⟩
        · subst h; simp at hu
        · exact ⟨v, b, by simpa using h⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hu
      cases b
      · exact Or.inl ⟨v, hu, by simp⟩
      · exact Or.inr ⟨v, hu, by simp⟩

private theorem enumC_nodup : ∀ (d : ℕ) (σ : List Bool), (enumC d σ).Nodup
  | 0, σ => List.nodup_singleton _
  | d + 1, σ => by
    refine List.Nodup.append (enumC_nodup d _) (enumC_nodup d _) ?_
    intro w h1 h2
    obtain ⟨u, hu, rfl⟩ := (mem_enumC d _ w).1 h1
    obtain ⟨v, hv, he⟩ := (mem_enumC d _ _).1 h2
    have := (List.append_inj he (by rw [hu, hv])).2
    simp at this

private theorem enumLE_eq : ∀ (d : ℕ) (σ : List Bool),
    enumLE d σ = (bitsList d).map fun u => u.reverse ++ σ
  | 0, σ => by simp [enumLE, bitsList]
  | d + 1, σ => by
    simp only [enumLE, bitsList, List.map_cons, List.reverse_nil, List.nil_append,
      List.map_append, List.map_map, enumLE_eq d]
    simp [Function.comp_def]

private theorem enumLE_perm (d : ℕ) : (enumLE d []).Perm (bitsList d) := by
  rw [enumLE_eq]
  simp only [List.append_nil]
  refine (List.perm_ext_iff_of_nodup ((bitsList_nodup d).map List.reverse_injective)
    (bitsList_nodup d)).2 fun w => ?_
  simp only [List.mem_map, mem_bitsList]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hw; exact ⟨w.reverse, by simpa using hw, by simp⟩

private theorem enumC_perm (S : ℕ) : (enumC S []).Perm ((coinList S).map List.ofFn) := by
  refine (List.perm_ext_iff_of_nodup (enumC_nodup S [])
    ((coinList_nodup S).map List.ofFn_injective)).2 fun w => ?_
  rw [mem_enumC, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i : Fin S => u[i.1]'(by omega), mem_coinList _ _, ?_⟩
    rw [List.append_nil]
    exact List.ext_getElem (by simp [hu]) (by intro i h1 h2; simp)
  · rintro ⟨c, -, rfl⟩
    exact ⟨_, by simp, (List.append_nil _).symm⟩

/-! ### Consistency -/

variable (cap S : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
  (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool)

-- **Transcript of message–reply pairs.** `tr ps = flatMap (p ↦ [p.1, p.2]) ps`.
def tr (ps : List (List Bool × List Bool)) : List (List Bool) := ps.flatMap fun p => [p.1, p.2]

/-- **Consistency of a coin string.** For a verifier message function $V_{\mathrm{msg}}$ and an
input $x$, `consP Vmsg x w p []` holds, and `consP Vmsg x w p ((m, a) :: rest)` holds when
$V_{\mathrm{msg}}(x, w, p) = m$ and `consP Vmsg x w (p ++ [m, a]) rest` holds: the verifier, on the
coin string $w$, sends every message of the transcript after the prefix $p$. -/
def consP (w : List Bool) : List (List Bool) → List (List Bool × List Bool) → Bool
  | _, [] => true
  | p, (m, a) :: rest => decide (Vmsg (x, w, p) = m) && consP w (p ++ [m, a]) rest

-- **Transcripts of an extension.** `tr (ps ++ [(m, a)]) = tr ps ++ [m, a]`.
theorem tr_append (ps : List (List Bool × List Bool)) (m a : List Bool) :
    tr (ps ++ [(m, a)]) = tr ps ++ [m, a] := by
  simp [tr]

private theorem consP_append (w : List Bool) (m a : List Bool) : ∀ (ps : List
    (List Bool × List Bool))
    (p : List (List Bool)), consP Vmsg x w p (ps ++ [(m, a)]) =
      (consP Vmsg x w p ps && decide (Vmsg (x, w, p ++ tr ps) = m))
  | [], p => by simp [consP, tr]
  | (m', a') :: ps, p => by
    simp only [List.cons_append, consP, consP_append w m a ps, tr, List.flatMap_cons,
      List.append_assoc, Bool.and_assoc]

/-- **The optimal value in consistency form.** For a message cap `cap`, a coin length `S`,
verifier functions `Vmsg` and `Vdec` and an input `x`, let $C$ be the coin strings of length `S`
in the order of `enumC S []` and $M$ the strings of length at most `cap` in the order of
`enumLE cap []`. Then `optC cap S Vmsg Vdec x ps 0` is the number of $w \in C$ with
`consP Vmsg x w [] ps` and `Vdec (x, w, tr ps)`, and
`optC cap S Vmsg Vdec x ps (k + 1)` is
$\sum_{m \in M} \max_{a \in M}$ `optC cap S Vmsg Vdec x (ps ++ [(m, a)]) k`. -/
def optC (ps : List (List Bool × List Bool)) : ℕ → ℕ
  | 0 => ((enumC S []).filter fun w => consP Vmsg x w [] ps && Vdec (x, w, tr ps)).length
  | k + 1 => ((enumLE cap []).map fun m => ((enumLE cap []).map fun a =>
      optC (ps ++ [(m, a)]) k).foldr max 0).sum

private theorem foldr_max_perm {l₁ l₂ : List (List Bool)} (h : l₁.Perm l₂) (f : List Bool → ℕ) :
    (l₁.map f).foldr max 0 = (l₂.map f).foldr max 0 := by
  rw [foldr_max_map_eq_sup, foldr_max_map_eq_sup, List.toFinset_eq_of_perm _ _ h]

/-- **The consistency form agrees with the optimal value.** For every number of rounds `k` and
every transcript `ps` of message–reply pairs, `optC cap S Vmsg Vdec x ps k` equals
`optValList cap Vmsg Vdec x (tr ps) k` on the coin strings `c` of length `S` (in the order of
`coinList S`) for which `consP Vmsg x (List.ofFn c) [] ps` holds. -/
theorem optC_eq_optValList : ∀ (k : ℕ) (ps : List (List Bool × List Bool)),
    optC cap S Vmsg Vdec x ps k = optValList cap Vmsg Vdec x (tr ps) k
      ((coinList S).filter fun c => consP Vmsg x (List.ofFn c) [] ps)
  | 0, ps => by
    rw [optC, optValList_zero, List.filter_filter,
      ((enumC_perm S).filter _).length_eq, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp [Bool.and_comm]
  | k + 1, ps => by
    rw [optC, optValList_succ]
    rw [((enumLE_perm cap).map _).sum_eq]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [foldr_max_perm (enumLE_perm cap)]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [optC_eq_optValList k, tr_append, List.filter_filter]
    congr 1
    refine List.filter_congr fun c _ => ?_
    rw [consP_append]
    simp [Bool.and_comm]

/-- **IP membership through the consistency form.** A decision problem $L$ in `IP` comes with
polynomials $s, r, q$ and polynomial-time verifier functions $V_{\mathrm{msg}}, V_{\mathrm{dec}}$
such that for every input $x$, $L(x)$ holds exactly when
`3 * optC (q.eval |x|) (s.eval |x|) Vmsg Vdec x [] (r.eval |x|)` is at least
$2 \cdot 2^{s(|x|)}$. -/
theorem exists_optC_spec_of_mem_IP {L : DecisionProblem} (hL : L ∈ IP) :
    ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTime Vmsg ∧ IsPolyTime Vdec ∧
    ∀ x, L x = true ↔
      3 * optC (q.eval x.length) (s.eval x.length) Vmsg Vdec x [] (r.eval x.length) ≥
        2 * 2 ^ (s.eval x.length) := by
  obtain ⟨s, r, q, Vmsg, Vdec, hm, hd, hspec⟩ := exists_optValList_spec_of_mem_IP hL
  refine ⟨s, r, q, Vmsg, Vdec, hm, hd, fun x => ?_⟩
  rw [hspec x, optC_eq_optValList]
  simp [consP, tr]

-- The value is at most the number of coin strings: `optC cap S Vmsg Vdec x ps k ≤ 2 ^ S`.
theorem optC_le (ps : List (List Bool × List Bool)) (k : ℕ) :
    optC cap S Vmsg Vdec x ps k ≤ 2 ^ S := by
  rw [optC_eq_optValList, optValList_eq_optVal _ _ _ _ _ _ _ ((coinList_nodup S).filter _)]
  refine (optVal_le_card _ _ _ _ _ _ _).trans ?_
  refine (Finset.card_le_univ _).trans ?_
  simp

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
