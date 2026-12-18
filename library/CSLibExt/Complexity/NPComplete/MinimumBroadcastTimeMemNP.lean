/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM BROADCAST TIME belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND49] MINIMUM BROADCAST TIME
(not read; unverified);
P. J. Slater, E. J. Cockayne and S. T. Hedetniemi, "Information dissemination in trees", SIAM
Journal on Computing 10 (1981), 692-701, doi:10.1137/0210052 (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MINIMUM BROADCAST TIME belongs to NP

A certificate for an instance `(n, es, v0s, K)` is a list `T` of `n` triples `(v, t, p)` listing
every vertex `v < n` once together with its arrival time `t ≤ K` and, when `t > 0`, the caller
vertex `p` that informs `v` at step `t`. The check `check i T` asks that the instance is well
formed, that `T` has length `n` and covers `{0, …, n - 1}` without repeating any vertex, that
`t = 0` iff `v ∈ v0s`, that for every `t > 0` the pair `(p, v)` is an edge of `es` with `p`
informed strictly before `t`, and that no two distinct vertices informed at the same positive step
share a caller.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  every well-formed feasible instance passes a certificate whose arrival times are compressed to
  `{0, …, n}`. Since every vertex of a feasible instance either lies in `v0s` or is an endpoint of
  an edge in `es`, `n ≤ |v0s| + 2 |es| ≤ |x|`, so the certificate has at most `10 (|x| + 1)²` bits
  on an encoding `x` (`length_certificate_le_of_decode`).
* `verify`: the check on bit strings, built on raw frames with
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` and a bounded-iteration pairwise distinctness
  loop (`polyPairwiseNo`) adapting the iteration pattern of `FrameLoop`; `checkRaw_eq` relates it
  to `check`.
* `minimumBroadcastTime_mem_NP`: MINIMUM BROADCAST TIME belongs to NP.

Source: proof derived here from `CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Pairwise distinctness over framed lists -/

/-- Check that no element of `xs` matches any later element under `R`. -/
private def pairwiseNo {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => !as.any (R a) && pairwiseNo R as

private theorem pairwiseNo_eq_true_iff {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    pairwiseNo (fun a b => decide (f a = f b)) xs = true ↔ (xs.map f).Nodup := by
  induction xs with
  | nil => simp [pairwiseNo]
  | cons a xs ih =>
    simp only [pairwiseNo, List.map_cons, List.nodup_cons, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, decide_eq_true_eq, ih, List.mem_map, not_exists, not_and]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun x hx hfx => h₁ x hx hfx.symm, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨fun x hx hfx => h₁ x hx hfx.symm, h₂⟩⟩

/-- Raw pairwise distinctness check over a framed sequence of bit strings. -/
private def pairwiseNoRaw (P : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => pairwiseNo P bs
  | none => false

private theorem pairwiseNoRaw_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool} {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b₁ b₂ a₁ a₂, bitDecode (α := α) b₁ = some a₁ →
      bitDecode (α := α) b₂ = some a₂ → P b₁ b₂ = Q a₁ a₂) :
    pairwiseNoRaw P x = pairwiseNo Q as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [pairwiseNoRaw, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba hrest ih =>
    simp only [pairwiseNo, ih]
    congr 2
    clear ih
    induction hrest with
    | nil => rfl
    | cons hba' _ ih' => simp [hPQ _ _ _ _ hba hba', ih']

private def nodupStep (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  delimit [v && (xs.isEmpty || !anyF P (firstFrame xs) (afterFrame xs))] ++ afterFrame xs

private theorem nodupStep_iterate (P : List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (nodupStep P)^[k] (delimit [v] ++ (bs.map delimit).flatten) =
        delimit [v && pairwiseNo P bs] ++ [] := by
  intro k
  induction k with
  | zero =>
    intro bs v h
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [pairwiseNo]
  | succ k ih =>
    intro bs v h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hfix : nodupStep P (delimit [v] ++ []) = delimit [v] ++ [] := by
        simp only [nodupStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
          Bool.true_or, Bool.and_true, List.headD_cons, afterFrame_nil]
      simp only [List.map_nil, List.flatten_nil, pairwiseNo]
      rw [hfix]
      simpa [pairwiseNo] using ih [] v (by simp)
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hany : anyF P b (bs.map delimit).flatten = bs.any (P b) := by
        simp [anyF, undelimitBlocks_flatten_delimit]
      have hs : nodupStep P (delimit [v] ++ ((b :: bs).map delimit).flatten) =
          delimit [v && !bs.any (P b)] ++ (bs.map delimit).flatten := by
        simp [nodupStep, hne, hany]
      rw [hs, ih bs (v && !bs.any (P b)) (by simp at h; omega)]
      simp only [pairwiseNo]
      cases v <;> cases bs.any (P b) <;> simp

private theorem length_nodupStep (P : List Bool → List Bool → Bool) (s : List Bool) :
    (nodupStep P s).length ≤ s.length + 3 := by
  have h₁ := length_afterFrame_le s
  have h₂ := length_afterFrame_le (afterFrame s)
  simp only [nodupStep, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyPairwiseNo {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => pairwiseNoRaw P (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime (nodupStep P) := by
    have hok := combine Bool.and (polyHead hF) (combine Bool.or (hA.comp polyIsEmpty)
      (polyNotB (polyAnyF hP (hA.comp hF) (hA.comp hA))))
    exact polyPack (hok.comp isPolyTime_singleton) (hA.comp hA)
  let init (s : List Bool) := delimit [true] ++ xs s
  have hinit : IsPolyTime init := polyPack (polyConst [true]) hxs
  have hiter := IsPolyTime.iterate hstep 9 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_nodupStep P t
    omega)
  have hloop := (hinit.comp hiter).comp (polyHead hF)
  have hframed := combine Bool.and (hxs.comp polyUndelimitBlocksIsSome) hloop
  convert hframed using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [pairwiseNoRaw, hx]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (init s)).length + 1 := by
      have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [init, List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    have hi : init s = delimit [true] ++ (bs.map delimit).flatten := by
      simp only [init]
      rw [← ex]
    simp only [pairwiseNoRaw, hx, Option.isSome_some, Bool.true_and]
    rw [hi, nodupStep_iterate P _ bs true (by rw [← hi]; exact hlen), firstFrame_delimit]
    simp

/-! ### The check on decoded instances -/

/-- A certificate lists `(v, t, p)` for each vertex `v`: its arrival time `t` and (when `t > 0`)
its caller `p`. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

private def edgeOk (n : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !(es.any fun e' => decide (e'.1 = e.2) && decide (e'.2 = e.1))

private def isEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => (decide (e.1 = u) && decide (e.2 = v)) ||
    (decide (e.1 = v) && decide (e.2 = u))

private def entryOk (n K : ℕ) (es : List (ℕ × ℕ)) (v0s : List ℕ) (T : Certificate)
    (r : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1 < n) && !decide (K < r.2.1) &&
    (decide (r.2.1 = 0) == v0s.any (fun u => decide (u = r.1))) &&
    (decide (r.2.1 = 0) ||
      (isEdge es r.2.2 r.1 &&
        T.any fun r' => decide (r'.1 = r.2.2) && decide (r'.2.1 < r.2.1)))

private def callerDistinct (r r' : ℕ × ℕ × ℕ) : Bool :=
  decide (r.1 = r'.1) || decide (r.2.1 = 0) ||
    !decide (r.2.1 = r'.2.1) || !decide (r.2.2 = r'.2.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MinimumBroadcastTimeInstance) (T : Certificate) : Bool :=
  pairwiseNo (fun a b => decide (a = b)) i.2.1 &&
    i.2.1.all (edgeOk i.1 i.2.1) &&
    pairwiseNo (fun a b => decide (a = b)) i.2.2.1 &&
    i.2.2.1.all (fun v => decide (v < i.1)) &&
    decide (0 < i.2.2.2) &&
    decide (T.length = i.1) &&
    pairwiseNo (fun r r' => decide (r.1 = r'.1)) T &&
    T.all (entryOk i.1 i.2.2.2 i.2.1 i.2.2.1 T) &&
    T.all (fun r => T.all (callerDistinct r))

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MinimumBroadcastTimeInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  classical
  obtain ⟨n, es, v0s, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hesNodup, hesOk⟩, hv0Nodup⟩, hv0Ok⟩, hK⟩, hTlen⟩, hTNodup⟩, hTentry⟩, hTcall⟩ := h
  have hesNd : es.Nodup := by
    simpa [List.map_id] using (pairwiseNo_eq_true_iff (id : ℕ × ℕ → ℕ × ℕ) es).mp hesNodup
  have hv0Nd : v0s.Nodup := by
    simpa [List.map_id] using (pairwiseNo_eq_true_iff (id : ℕ → ℕ) v0s).mp hv0Nodup
  have hTNd : (T.map Prod.fst).Nodup := (pairwiseNo_eq_true_iff Prod.fst T).mp hTNodup
  have hesProp : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    intro e he
    have := hesOk e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.any_eq_false] at this
    refine ⟨this.1.1.1, this.1.1.2, this.1.2, fun hrev => ?_⟩
    exact this.2 (e.2, e.1) hrev ⟨rfl, rfl⟩
  have hWF : WellFormed (n, es, v0s, K) := ⟨⟨hesNd, hesProp⟩, hv0Nd, hv0Ok, hK⟩
  have hEntry : ∀ r ∈ T, r.1 < n ∧ r.2.1 ≤ K ∧ (r.2.1 = 0 ↔ r.1 ∈ v0s) ∧
      (r.2.1 ≠ 0 → ((r.2.2, r.1) ∈ es ∨ (r.1, r.2.2) ∈ es) ∧
        ∃ r' ∈ T, r'.1 = r.2.2 ∧ r'.2.1 < r.2.1) := by
    intro r hr
    have := hTentry r hr
    simp only [entryOk, isEdge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, List.any_eq_true] at this
    have h0iff : r.2.1 = 0 ↔ r.1 ∈ v0s := by
      have hb := Bool.eq_iff_iff.mp this.1.2
      simp only [decide_eq_true_eq, List.any_eq_true] at hb
      exact ⟨fun h0 => by obtain ⟨u, hu, rfl⟩ := hb.mp h0; exact hu,
        fun hv => hb.mpr ⟨r.1, hv, rfl⟩⟩
    refine ⟨this.1.1.1, by omega, h0iff, ?_⟩
    intro hne
    rcases this.2 with h0 | ⟨⟨e, he, hmatch⟩, ⟨r', hr', hp, hlt⟩⟩
    · exact absurd h0 hne
    · refine ⟨?_, r', hr', hp, hlt⟩
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by cases e; simp_all)
      · exact Or.inr (by cases e; simp_all)
  have hCall : ∀ r ∈ T, ∀ r' ∈ T, 0 < r.2.1 → r.2.1 = r'.2.1 → r.2.2 = r'.2.2 → r.1 = r'.1 := by
    intro r hr r' hr' hpos ht hp
    have := hTcall r hr r' hr'
    simp only [callerDistinct, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    rcases this with ((h1 | h2) | h3) | h4
    · exact h1
    · omega
    · exact absurd ht h3
    · exact absurd hp h4
  have hcov : ∀ v : Fin n, ∃ r ∈ T, r.1 = v.val := by
    have hsub : (T.map Prod.fst).toFinset ⊆ Finset.range n := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact Finset.mem_range.mpr (hEntry r hr).1
    have hcard : (Finset.range n).card ≤ (T.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hTNd, List.length_map, hTlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro v
    have hv : v.val ∈ (T.map Prod.fst).toFinset := heq ▸ Finset.mem_range.mpr v.isLt
    rw [List.mem_toFinset, List.mem_map] at hv
    exact hv
  let ent (v : Fin n) : ℕ × ℕ × ℕ := Classical.choose (hcov v)
  have hent_mem (v : Fin n) : ent v ∈ T := (Classical.choose_spec (hcov v)).1
  have hent_fst (v : Fin n) : (ent v).1 = v.val := (Classical.choose_spec (hcov v)).2
  let t (v : Fin n) : ℕ := (ent v).2.1
  let p (v : Fin n) : Fin n :=
    if hlt : (ent v).2.2 < n then ⟨(ent v).2.2, hlt⟩ else v
  have ht_le (v : Fin n) : t v ≤ K := (hEntry _ (hent_mem v)).2.1
  have ht_zero (v : Fin n) : t v = 0 ↔ v ∈ baseSet (n, es, v0s, K) := by
    simpa [t, baseSet, hent_fst v] using (hEntry _ (hent_mem v)).2.2.1
  have hstep_prop (v : Fin n) (hv : 0 < t v) :
      (Graph (n, es, v0s, K)).Adj (p v) v ∧ t (p v) < t v ∧ (p v).val = (ent v).2.2 := by
    have hvne : (ent v).2.1 ≠ 0 := by dsimp only [t] at hv; omega
    obtain ⟨hedge, r', hr', hr'fst, hr'lt⟩ := (hEntry _ (hent_mem v)).2.2.2 hvne
    have hp_lt : (ent v).2.2 < n := by
      rcases hedge with h1 | h2
      · exact (hesProp _ h1).1
      · exact (hesProp _ h2).2.1
    have hp_ne : (ent v).2.2 ≠ v.val := by
      rw [← hent_fst v]
      rcases hedge with h1 | h2
      · exact (hesProp _ h1).2.2.1
      · exact ((hesProp _ h2).2.2.1).symm
    have hp_val : (p v).val = (ent v).2.2 := by simp [p, hp_lt]
    have hreq : r' = ent (p v) :=
      (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hTNd)).mp hTNd
        r' hr' (ent (p v)) (hent_mem (p v)) (by rw [hr'fst, hent_fst, hp_val])
    have hadj : (Graph (n, es, v0s, K)).Adj (p v) v := by
      change p v ≠ v ∧ (((p v).val, v.val) ∈ es ∨ (v.val, (p v).val) ∈ es)
      refine ⟨fun heq => hp_ne (by rw [← hp_val, heq]), ?_⟩
      rw [hp_val, ← hent_fst v]
      exact hedge
    exact ⟨hadj, by simpa [t, hreq] using hr'lt, hp_val⟩
  refine ⟨hWF, fun j => {v : Fin n | t v ≤ j},
    fun j => {e : Sym2 (Fin n) | ∃ v : Fin n, t v = j ∧ e = s(p v, v)}, ?_, ?_, ?_⟩
  · ext v
    simp [ht_zero v]
  · ext v
    simp [ht_le v]
  · intro j hj hjK
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro e ⟨v, hv, rfl⟩
      exact (hstep_prop v (by omega)).1
    · rintro e ⟨v, hv, rfl⟩
      have hlt := (hstep_prop v (by omega)).2.1
      exact ⟨p v, v, rfl, by simp only [Set.mem_ofPred_eq]; omega,
        by simp only [Set.mem_ofPred_eq]; omega⟩
    · rintro e ⟨v, hv, rfl⟩ e' ⟨v', hv', rfl⟩ hne x hx hx'
      have hlt := (hstep_prop v (by omega)).2.1
      have hlt' := (hstep_prop v' (by omega)).2.1
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with hx' | hx'
      · have hpv := (hstep_prop v (by omega)).2.2
        have hpv' := (hstep_prop v' (by omega)).2.2
        have hveq : v.val = v'.val := by
          rw [← hent_fst v, ← hent_fst v']
          exact hCall _ (hent_mem v) _ (hent_mem v')
            (show 0 < (ent v).2.1 by dsimp only [t] at hv; omega)
            (show (ent v).2.1 = (ent v').2.1 by dsimp only [t] at hv hv'; omega)
            (by rw [← hpv, ← hpv', hx'])
        exact hne (by rw [Fin.ext hveq])
      · rw [hx'] at hlt; omega
      · rw [← hx'] at hlt'; omega
      · exact hne (by rw [hx'])
    · ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hw
        by_cases hlt : t w ≤ j - 1
        · exact Or.inl hlt
        · exact Or.inr ⟨p w, w, by omega, rfl⟩
      · rintro (hw | ⟨u, v, hv, heq⟩)
        · omega
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have := (hstep_prop u (by omega)).2.1
            omega

/-! ### Completeness and certificate size -/

/-- A well-formed feasible instance admits a schedule with arrival times in `{0, …, n}`. -/
private theorem exists_schedule {i : MinimumBroadcastTimeInstance}
    (hf : MinimumBroadcastTimeFeasible i) :
    ∃ (t : Fin i.1 → ℕ) (p : Fin i.1 → Fin i.1),
      (∀ v, t v ≤ i.2.2.2) ∧ (∀ v, t v ≤ i.1) ∧ (∀ v, t v = 0 ↔ v ∈ baseSet i) ∧
      (∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v) ∧
      (∀ v v', 0 < t v → t v = t v' → p v = p v' → v = v') := by
  classical
  obtain ⟨V, E, hV0, hVK, hstep⟩ := hf
  have hex (v : Fin i.1) : ∃ j, j ≤ i.2.2.2 ∧ v ∈ V j := ⟨i.2.2.2, le_rfl, hVK ▸ Set.mem_univ v⟩
  let t₀ (v : Fin i.1) : ℕ := Nat.find (hex v)
  have ht₀_le (v : Fin i.1) : t₀ v ≤ i.2.2.2 := (Nat.find_spec (hex v)).1
  have ht₀_mem (v : Fin i.1) : v ∈ V (t₀ v) := (Nat.find_spec (hex v)).2
  have ht₀_min (v : Fin i.1) {j : ℕ} (hj : j < t₀ v) : v ∉ V j := fun hmem =>
    Nat.find_min (hex v) hj ⟨hj.le.trans (ht₀_le v), hmem⟩
  have ht₀_zero (v : Fin i.1) : t₀ v = 0 ↔ v ∈ baseSet i := by
    constructor
    · intro h0
      rw [← hV0, ← h0]
      exact ht₀_mem v
    · intro hv
      have hle : t₀ v ≤ 0 := Nat.find_min' (hex v) ⟨Nat.zero_le _, hV0 ▸ hv⟩
      omega
  have hcaller_ex (v : Fin i.1) (hv : 0 < t₀ v) : ∃ u : Fin i.1, s(u, v) ∈ E (t₀ v) := by
    obtain ⟨-, -, -, hVeq⟩ := hstep (t₀ v) hv (ht₀_le v)
    have hmem := ht₀_mem v
    rw [hVeq] at hmem
    rcases hmem with hprev | ⟨u, hu⟩
    · exact absurd hprev (ht₀_min v (by omega))
    · exact ⟨u, hu⟩
  let p (v : Fin i.1) : Fin i.1 :=
    if hv : 0 < t₀ v then Classical.choose (hcaller_ex v hv) else v
  have hp_edge (v : Fin i.1) (hv : 0 < t₀ v) : s(p v, v) ∈ E (t₀ v) := by
    simp only [p, hv, dite_true]
    exact Classical.choose_spec (hcaller_ex v hv)
  have hp_adj_lt (v : Fin i.1) (hv : 0 < t₀ v) :
      (Graph i).Adj (p v) v ∧ t₀ (p v) < t₀ v := by
    obtain ⟨hsub, hone, -, -⟩ := hstep (t₀ v) hv (ht₀_le v)
    have he := hp_edge v hv
    refine ⟨hsub he, ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hone _ he
    rw [Sym2.eq_iff] at hab
    have hvnot : v ∉ V (t₀ v - 1) := ht₀_min v (by omega)
    have hp_prev : p v ∈ V (t₀ v - 1) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact absurd ha hvnot
    have hle : t₀ (p v) ≤ t₀ v - 1 :=
      Nat.find_min' (hex (p v)) ⟨(Nat.sub_le _ _).trans (ht₀_le v), hp_prev⟩
    omega
  have hp_inj (v v' : Fin i.1) (hv : 0 < t₀ v) (ht : t₀ v = t₀ v') (hp : p v = p v') : v = v' := by
    obtain ⟨-, -, hdisj, -⟩ := hstep (t₀ v) hv (ht₀_le v)
    have he := hp_edge v hv
    have he' : s(p v', v') ∈ E (t₀ v) := ht ▸ hp_edge v' (by omega)
    have hsame : s(p v, v) = s(p v', v') := by
      by_contra hne
      exact hdisj _ he _ he' hne (p v) (by simp) (by simp [hp])
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rfl
    · have := (hp_adj_lt v hv).2
      rw [h1, ← ht] at this
      omega
  -- Compress the positive arrival times into `{1, …, n}`.
  let posVals : Finset ℕ := (Finset.univ.image t₀).filter (0 < ·)
  let t (v : Fin i.1) : ℕ := (posVals.filter (· ≤ t₀ v)).card
  have ht_zero (v : Fin i.1) : t v = 0 ↔ t₀ v = 0 := by
    constructor
    · intro h0
      by_contra hne
      have hmem : t₀ v ∈ posVals.filter (· ≤ t₀ v) := by
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨⟨v, rfl⟩, by omega⟩, le_rfl⟩
      have hpos : 0 < t v := Finset.card_pos.mpr ⟨t₀ v, hmem⟩
      omega
    · intro h0
      have hemp : posVals.filter (· ≤ t₀ v) = ∅ := by
        ext m
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, h0,
          Nat.le_zero, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨-, hpos⟩ hm
        omega
      simp [t, hemp]
  have ht_le_t₀ (v : Fin i.1) : t v ≤ t₀ v := by
    have hsub : posVals.filter (· ≤ t₀ v) ⊆ Finset.Icc 1 (t₀ v) := by
      intro m hm
      simp only [posVals, Finset.mem_filter] at hm
      exact Finset.mem_Icc.mpr ⟨hm.1.2, hm.2⟩
    calc t v ≤ (Finset.Icc 1 (t₀ v)).card := Finset.card_le_card hsub
      _ = t₀ v := by simp
  have ht_le_n (v : Fin i.1) : t v ≤ i.1 := by
    calc t v ≤ posVals.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ.image t₀).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin i.1)).card := Finset.card_image_le
      _ = i.1 := by simp
  have ht_lt {u v : Fin i.1} (h : t₀ u < t₀ v) : t u < t v := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun m hm => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.trans h.le⟩
    · have hmem : t₀ v ∈ posVals.filter (· ≤ t₀ v) := by
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨⟨v, rfl⟩, by omega⟩, le_rfl⟩
      rw [← heq, Finset.mem_filter] at hmem
      omega
  refine ⟨t, p, fun v => (ht_le_t₀ v).trans (ht₀_le v), ht_le_n,
    fun v => (ht_zero v).trans (ht₀_zero v), ?_, ?_⟩
  · intro v hv
    have hv₀ : 0 < t₀ v := by
      by_contra h0
      have := (ht_zero v).mpr (by omega)
      omega
    exact ⟨(hp_adj_lt v hv₀).1, ht_lt (hp_adj_lt v hv₀).2⟩
  · intro v v' hv ht hp
    have hv₀ : 0 < t₀ v := by
      by_contra h0
      have := (ht_zero v).mpr (by omega)
      omega
    have ht₀_eq : t₀ v = t₀ v' := by
      rcases lt_trichotomy (t₀ v) (t₀ v') with hlt | heq | hgt
      · exact absurd (ht_lt hlt) (by omega)
      · exact heq
      · exact absurd (ht_lt hgt) (by omega)
    exact hp_inj v v' hv₀ ht₀_eq hp

private theorem check_complete {i : MinimumBroadcastTimeInstance} (hw : WellFormed i)
    {t : Fin i.1 → ℕ} {p : Fin i.1 → Fin i.1}
    (htK : ∀ v, t v ≤ i.2.2.2) (ht0 : ∀ v, t v = 0 ↔ v ∈ baseSet i)
    (hstep : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v)
    (hinj : ∀ v v', 0 < t v → t v = t v' → p v = p v' → v = v') :
    check i (List.ofFn fun v : Fin i.1 => (v.val, t v, if 0 < t v then (p v).val else 0)) =
      true := by
  obtain ⟨n, es, v0s, K⟩ := i
  obtain ⟨⟨hesNd, hesProp⟩, hv0Nd, hv0Ok, hK⟩ := hw
  dsimp only at htK ht0 hstep hinj ⊢
  let T : Certificate := List.ofFn fun v : Fin n => (v.val, t v, if 0 < t v then (p v).val else 0)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hv0Ok⟩, hK⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · exact (pairwiseNo_eq_true_iff (id : ℕ × ℕ → ℕ × ℕ) es).mpr (by simpa [List.map_id] using hesNd)
  · intro e he
    obtain ⟨h1, h2, hne, hrev⟩ := hesProp e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.any_eq_false]
    refine ⟨⟨⟨h1, h2⟩, hne⟩, fun e' he' => ?_⟩
    rintro ⟨h1', h2'⟩
    exact hrev (by cases e'; simp_all)
  · exact (pairwiseNo_eq_true_iff (id : ℕ → ℕ) v0s).mpr (by simpa [List.map_id] using hv0Nd)
  · apply (pairwiseNo_eq_true_iff Prod.fst T).mpr
    have hmap : T.map Prod.fst = List.ofFn (fun v : Fin n => v.val) := by
      simp [T, List.map_ofFn, Function.comp_def]
    rw [hmap, List.nodup_ofFn]
    exact Fin.val_injective
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    simp only [entryOk, isEdge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, List.any_eq_true]
    refine ⟨⟨⟨v.isLt, by have := htK v; omega⟩, ?_⟩, ?_⟩
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h0 => ⟨v.val, (ht0 v).mp h0, rfl⟩,
        fun ⟨u, hu, heq⟩ => (ht0 v).mpr (by simpa [baseSet, ← heq] using hu)⟩
    · by_cases h0 : t v = 0
      · exact Or.inl h0
      · right
        have hpos : 0 < t v := by omega
        obtain ⟨hadj, hlt⟩ := hstep v hpos
        simp only [hpos, ↓reduceIte]
        refine ⟨?_, ((p v).val, t (p v), if 0 < t (p v) then (p (p v)).val else 0),
          List.mem_ofFn.mpr ⟨p v, rfl⟩, rfl, hlt⟩
        rcases hadj.2 with h1 | h2
        · exact ⟨((p v).val, v.val), h1, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v.val, (p v).val), h2, Or.inr ⟨rfl, rfl⟩⟩
  · intro r hr r' hr'
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨v', rfl⟩ := List.mem_ofFn.mp hr'
    simp only [callerDistinct, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    by_cases hv0 : t v = 0
    · exact Or.inl (Or.inl (Or.inr hv0))
    · by_cases ht : t v = t v'
      · have hpos : 0 < t v := by omega
        have hpos' : 0 < t v' := by omega
        simp only [hpos, hpos', ↓reduceIte]
        by_cases hp : (p v).val = (p v').val
        · exact Or.inl (Or.inl (Or.inl (congrArg Fin.val (hinj v v' hpos ht (Fin.ext hp)))))
        · exact Or.inr hp
      · exact Or.inl (Or.inr ht)

private theorem length_encode_triples_le (T : Certificate) (a : ℕ)
    (h : ∀ r ∈ T, r.1.size ≤ a ∧ r.2.1.size ≤ a ∧ r.2.2.size ≤ a) :
    (bitEncode T).length ≤ T.length * (10 * a + 5) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r T ih =>
    have hr := h r (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    have hrlen : (bitEncode r).length ≤ 5 * a + 2 := by
      change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** Every vertex of a feasible instance either belongs to `v0s` or is
an endpoint of an edge in `es`, so `n ≤ |x|` and the compressed schedule certificate has at most
`10 (|x| + 1)²` bits. -/
private theorem length_certificate_le_of_decode {x : List Bool}
    {i : MinimumBroadcastTimeInstance} (hx : bitDecode x = some i)
    {t : Fin i.1 → ℕ} {p : Fin i.1 → Fin i.1}
    (htn : ∀ v, t v ≤ i.1) (ht0 : ∀ v, t v = 0 ↔ v ∈ baseSet i)
    (hstep : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v) :
    (bitEncode (List.ofFn fun v : Fin i.1 =>
      (v.val, t v, if 0 < t v then (p v).val else 0))).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, v0s, K⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, hEp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Vp, Kp, rfl, hVp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have en : decodeNat Np = n := Option.some.inj hNp
  have hesLen : es.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hv0Len : v0s.length ≤ Vp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hVp
  have hn_bound : n ≤ v0s.length + 2 * es.length := by
    have hsub : Finset.range n ⊆
        v0s.toFinset ∪ (es.map Prod.fst).toFinset ∪ (es.map Prod.snd).toFinset := by
      intro k hk
      let v : Fin n := ⟨k, Finset.mem_range.mp hk⟩
      by_cases h0 : t v = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (List.mem_toFinset.mpr ((ht0 v).mp h0)))
      · obtain ⟨hadj, -⟩ := hstep v (by omega)
        rcases hadj.2 with h1 | h2
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h1, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩)))
    have hcard := Finset.card_le_card hsub
    have h1 := List.toFinset_card_le v0s
    have h2 := List.toFinset_card_le (es.map Prod.fst)
    have h3 := List.toFinset_card_le (es.map Prod.snd)
    have hu1 := Finset.card_union_le (v0s.toFinset ∪ (es.map Prod.fst).toFinset)
      (es.map Prod.snd).toFinset
    have hu2 := Finset.card_union_le v0s.toFinset (es.map Prod.fst).toFinset
    simp only [Finset.card_range, List.length_map] at hcard h2 h3
    omega
  have hnsize : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  let T : Certificate := List.ofFn fun v : Fin n => (v.val, t v, if 0 < t v then (p v).val else 0)
  have hsizes : ∀ r ∈ T, r.1.size ≤ n.size ∧ r.2.1.size ≤ n.size ∧ r.2.2.size ≤ n.size := by
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨Nat.size_le_size v.isLt.le, Nat.size_le_size (htn v), ?_⟩
    split_ifs
    · exact Nat.size_le_size (p v).isLt.le
    · exact Nat.size_le_size (Nat.zero_le n)
  have hTlen := length_encode_triples_le T n.size hsizes
  simp only [T, List.length_ofFn] at hTlen
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + (2 * Vp.length + 1 + Kp.length))
  have hnX : n ≤ X := by omega
  have hmul : n * (10 * n.size + 5) ≤ X * (10 * (X + 1)) :=
    Nat.mul_le_mul hnX (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

private def pairEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def revEdgeEqRaw (e e' : List Bool) : Bool :=
  decide (decodeNat (firstFrame e') = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame e') = decodeNat (firstFrame e))

private def edgeOkRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF revEdgeEqRaw e (afterFrame c)

private def isEdgeMatchRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

private def callerBeforeRaw (c r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r') = decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame r')) < decodeNat (afterFrame c))

private def entryOkRaw (c r : List Bool) : Bool :=
  let x := firstFrame c
  let W := afterFrame c
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let V0 := firstFrame (afterFrame (afterFrame x))
  let K := afterFrame (afterFrame (afterFrame x))
  let v := firstFrame r
  let t := firstFrame (afterFrame r)
  let p := afterFrame (afterFrame r)
  decide (decodeNat v < decodeNat N) && !decide (decodeNat K < decodeNat t) &&
    (t.isEmpty == anyF (fun a b => decide (decodeNat b = decodeNat a)) v V0) &&
    (t.isEmpty ||
      (anyF isEdgeMatchRaw (delimit p ++ v) E && anyF callerBeforeRaw (delimit p ++ t) W))

private def callerDistinctRaw (r r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame r')) ||
    (firstFrame (afterFrame r)).isEmpty ||
    !decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame r'))) ||
    !decide (decodeNat (afterFrame (afterFrame r)) = decodeNat (afterFrame (afterFrame r')))

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let V0 := firstFrame (afterFrame (afterFrame x))
  let K := afterFrame (afterFrame (afterFrame x))
  pairwiseNoRaw pairEqRaw E &&
    allF edgeOkRaw (delimit N ++ E) E &&
    pairwiseNoRaw (fun a b => decide (decodeNat a = decodeNat b)) V0 &&
    allF (fun N v => decide (decodeNat v < decodeNat N)) N V0 &&
    !K.isEmpty &&
    frameCountEq N w &&
    pairwiseNoRaw (fun r r' => decide (decodeNat (firstFrame r) = decodeNat (firstFrame r'))) w &&
    allF entryOkRaw (delimit x ++ w) w &&
    allF (fun W r => allF callerDistinctRaw r W) w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumBroadcastTimeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_eq_decide_zero (p : List Bool) :
    p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]

private theorem pairEqRaw_eq {a b : List Bool} {x y : ℕ × ℕ}
    (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    pairEqRaw a b = decide (x = y) := by
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [pairEqRaw, Option.some.inj ha₁, Option.some.inj ha₂,
    Option.some.inj hb₁, Option.some.inj hb₂, Prod.mk.injEq, Bool.decide_and]

private theorem edgeOkRaw_eq (N E e : List Bool) {es : List (ℕ × ℕ)} {ed : ℕ × ℕ}
    (hE : bitDecode E = some es) (he : bitDecode e = some ed) :
    edgeOkRaw (delimit N ++ E) e = edgeOk (decodeNat N) es ed := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj he₁, Option.some.inj he₂]
  congr 2
  rw [anyF_decode hE]
  intro b a hb
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [revEdgeEqRaw, Option.some.inj hb₁, Option.some.inj hb₂,
    Option.some.inj he₁, Option.some.inj he₂]

private theorem entryOkRaw_eq {x w r : List Bool} {i : MinimumBroadcastTimeInstance}
    {T : Certificate} {ent : ℕ × ℕ × ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) (hr : bitDecode r = some ent) :
    entryOkRaw (delimit x ++ w) r = entryOk i.1 i.2.2.2 i.2.1 i.2.2.1 T ent := by
  obtain ⟨n, es, v0s, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hV0, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hv, hr₁⟩ := decode_pair_fields hr
  obtain ⟨ht, hp⟩ := decode_pair_fields hr₁
  simp only [entryOkRaw, entryOk, isEdge, firstFrame_delimit, afterFrame_delimit,
    isEmpty_eq_decide_zero, Option.some.inj hN, Option.some.inj hK,
    Option.some.inj hv, Option.some.inj ht]
  rw [anyF_decode hV0 (Q := fun u => decide (u = ent.1))
      (fun b u hb => by simp [Option.some.inj hb, Option.some.inj hv]),
    anyF_decode hE (Q := fun e => (decide (e.1 = ent.2.2) && decide (e.2 = ent.1)) ||
        (decide (e.1 = ent.1) && decide (e.2 = ent.2.2))) (fun b e hb => by
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      simp [isEdgeMatchRaw, Option.some.inj hb₁, Option.some.inj hb₂,
        Option.some.inj hp, Option.some.inj hv]),
    anyF_decode hw (Q := fun r' => decide (r'.1 = ent.2.2) && decide (r'.2.1 < ent.2.1))
      (fun b r' hb => by
      obtain ⟨hb₁, hb'⟩ := decode_pair_fields hb
      obtain ⟨hb₂, -⟩ := decode_pair_fields hb'
      simp [callerBeforeRaw, Option.some.inj hb₁, Option.some.inj hb₂,
        Option.some.inj hp, Option.some.inj ht])]

private theorem callerDistinctRaw_eq {r r' : List Bool} {a b : ℕ × ℕ × ℕ}
    (hr : bitDecode r = some a) (hr' : bitDecode r' = some b) :
    callerDistinctRaw r r' = callerDistinct a b := by
  obtain ⟨ha₁, ha'⟩ := decode_pair_fields hr
  obtain ⟨ha₂, ha₃⟩ := decode_pair_fields ha'
  obtain ⟨hb₁, hb'⟩ := decode_pair_fields hr'
  obtain ⟨hb₂, hb₃⟩ := decode_pair_fields hb'
  simp only [callerDistinctRaw, callerDistinct, isEmpty_eq_decide_zero,
    Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj ha₃,
    Option.some.inj hb₁, Option.some.inj hb₂, Option.some.inj hb₃]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumBroadcastTimeInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, es, v0s, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hV0, hK⟩ := decode_pair_fields hx₂
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [pairwiseNoRaw_decode hE (Q := fun a b => decide (a = b))
      (fun _ _ _ _ ha hb => pairEqRaw_eq ha hb),
    allF_decode hE (Q := edgeOk (decodeNat (firstFrame x)) es)
      (fun e ed he => edgeOkRaw_eq _ _ e hE he),
    pairwiseNoRaw_decode hV0 (Q := fun a b => decide (a = b)) (fun _ _ _ _ ha hb => by
      simp [Option.some.inj ha, Option.some.inj hb]),
    allF_decode hV0 (Q := fun v => decide (v < n)) (fun v u hv => by simp [Option.some.inj hv, en]),
    frameCountEq_decode hw,
    pairwiseNoRaw_decode hw (Q := fun r r' => decide (r.1 = r'.1)) (fun _ _ _ _ ha hb => by
      obtain ⟨ha₁, -⟩ := decode_pair_fields ha
      obtain ⟨hb₁, -⟩ := decode_pair_fields hb
      simp [Option.some.inj ha₁, Option.some.inj hb₁]),
    allF_decode hw (Q := entryOk n K es v0s T) (fun r ent hr => entryOkRaw_eq hx hw hr),
    allF_decode (P := fun W r => allF callerDistinctRaw r W) hw
      (Q := fun r => T.all (callerDistinct r))
      (fun r a hr => allF_decode hw (Q := callerDistinct a)
        (fun r' b hr' => callerDistinctRaw_eq hr hr')),
    en, isEmpty_eq_decide_zero, ek]
  have hpos : (!decide (K = 0)) = decide (0 < K) := by cases K <;> rfl
  rw [hpos]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA))
  have hRev : IsPolyTime fun s => revEdgeEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  have hEdgeOk : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  have hEdgeMatch : IsPolyTime fun s => isEdgeMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hCallerBefore : IsPolyTime fun s => callerBeforeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatLt ((hA.comp hA).comp hF) (hF.comp hA))
  have hEntryOk : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) := by
    have hx := hF.comp hF
    have hW' := hF.comp hA
    have hN := hx.comp hF
    have hE := (hx.comp hA).comp hF
    have hV0 := ((hx.comp hA).comp hA).comp hF
    have hK := ((hx.comp hA).comp hA).comp hA
    have hv := hA.comp hF
    have ht := (hA.comp hA).comp hF
    have hp := (hA.comp hA).comp hA
    have hmemV0 := polyAnyF (P := fun a b => decide (decodeNat b = decodeNat a))
      (polyNatEq hA hF) hv hV0
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt hv hN) (polyNotB (polyNatLt hK ht)))
      (combine (fun a b => a == b) (ht.comp polyIsEmpty) hmemV0))
      (combine Bool.or (ht.comp polyIsEmpty)
        (combine Bool.and (polyAnyF hEdgeMatch (polyPack hp hv) hE)
          (polyAnyF hCallerBefore (polyPack hp ht) hW')))
  have hCallDist : IsPolyTime fun s => callerDistinctRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (hF.comp hF) (hA.comp hF)) ((hF.comp hA).comp hF |>.comp polyIsEmpty))
      (polyNotB (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF))))
      (polyNotB (polyNatEq ((hF.comp hA).comp hA) ((hA.comp hA).comp hA)))
  have hCallRow : IsPolyTime fun s => allF callerDistinctRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCallDist hA hF
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hV0 := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have c₁ := polyPairwiseNo hPair hE
  have c₂ := polyAllF hEdgeOk (polyPack hN hE) hE
  have c₃ := polyPairwiseNo (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq hF hA) hV0
  have c₄ := polyAllF (P := fun N v => decide (decodeNat v < decodeNat N)) (polyNatLt hA hF) hN hV0
  have c₅ := polyNotB (hK.comp polyIsEmpty)
  have c₆ := polyFrameCountEq hN hW
  have c₇ := polyPairwiseNo (P := fun r r' => decide (decodeNat (firstFrame r) =
    decodeNat (firstFrame r'))) (polyNatEq (hF.comp hF) (hA.comp hF)) hW
  have c₈ := polyAllF hEntryOk (polyPack hX hW) hW
  have c₉ := polyAllF (P := fun W r => allF callerDistinctRaw r W) hCallRow hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      c₁ c₂) c₃) c₄) c₅) c₆) c₇) c₈) c₉

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumBroadcastTimeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **MINIMUM BROADCAST TIME belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumBroadcastTime_mem_NP :
    minimumBroadcastTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumBroadcastTimeInstance) x with
  | none =>
    simp [minimumBroadcastTimeDec, verify, hx]
  | some i =>
    simp only [minimumBroadcastTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, p, htK, htn, ht0, hstep, hinj⟩ := exists_schedule hf
      let T : Certificate :=
        List.ofFn fun v : Fin i.1 => (v.val, t v, if 0 < t v then (p v).val else 0)
      refine ⟨bitEncode T, ?_, ?_⟩
      · simpa using length_certificate_le_of_decode hx htn ht0 hstep
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode T)]
        exact check_complete hw htK ht0 hstep hinj
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
