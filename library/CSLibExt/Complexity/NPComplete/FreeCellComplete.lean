/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellSound

/-!
# GENERALIZED FREECELL: completeness for formulas satisfying `FormulaOK`

For a satisfying assignment, move the true tops onto the sinks and dig the corresponding piles,
placing each resource on its dump card. For each clause `j`, if the first literal is true, put
`b j` on its resource. Otherwise put `g j` on the chosen true literal's resource and `b j` on
`y j`. Send `z j` to the foundations. Then send the guards there, put the false tops on the
sink twins, dig the false literal piles and put the remaining cards `g` on their second resources.
The piles are now weakly decreasing in value from bottom to top, so foundation moves finish.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget

open List Relation
open scoped List

variable {k : ℕ} {φ : List (List (ℕ × Bool))}

/-! ### Moves that keep track of the cards in play -/

/- The cards of the tableau `f`, with the list `R` of cards on the foundations, are the cards of
the initial tableau. -/
private def Track (k : ℕ) (φ : List (List (ℕ × Bool))) (f : PileId → List Card) (R : List Card) :
    Prop :=
  ((ids k φ.length).map f).flatten ++ R ~ ((ids k φ.length).map (pile0 k φ)).flatten

/- The tableau `g` is reachable from the tableau `f`, both without free cell cards. -/
private def Reach (k : ℕ) (φ : List (List (ℕ × Bool))) (f g : PileId → List Card) : Prop :=
  ReflTransGen (Move (task k φ)) ((ids k φ.length).map f, []) ((ids k φ.length).map g, [])

private theorem Reach.refl' (f : PileId → List Card) : Reach k φ f f := ReflTransGen.refl

private theorem Reach.trans' {f g h : PileId → List Card} (h₁ : Reach k φ f g)
    (h₂ : Reach k φ g h) :
    Reach k φ f h := ReflTransGen.trans h₁ h₂

private theorem step_onto {f : PileId → List Card} {R : List Card} (hT : Track k φ f R)
    {a a' : PileId}
    (ha : a ∈ ids k φ.length) (ha' : a' ∈ ids k φ.length) (haa : a ≠ a') {p : List Card}
    {x : Card} (hfa : f a = p ++ [x]) (hp : p ≠ []) (hm : Matches x (f a')) :
    Reach k φ f (Function.update (Function.update f a p) a' (f a' ++ [x])) ∧
      Track k φ (Function.update (Function.update f a p) a' (f a' ++ [x])) R :=
  ⟨ReflTransGen.single (move_onto_map nodup_ids ha ha' haa hfa hp hm),
    ((flatten_move_perm nodup_ids ha ha' haa hfa).append_right R).trans hT⟩

private theorem step_found {f : PileId → List Card} {R : List Card} (hT : Track k φ f R)
    {a : PileId}
    (ha : a ∈ ids k φ.length) {p : List Card} {x : Card} (hfa : f a = p ++ [x]) (hp : p ≠ [])
    (hf : ∀ y ∈ ((ids k φ.length).map (Function.update f a p)).flatten, y.1 = x.1 →
      ¬ y.2 < x.2) :
    Reach k φ f (Function.update f a p) ∧ Track k φ (Function.update f a p) (R ++ [x]) := by
  refine ⟨ReflTransGen.single (move_found_map nodup_ids ha hfa hp hf), ?_⟩
  refine Perm.trans ?_ hT
  have h := flatten_found_perm nodup_ids ha hfa
  rw [List.perm_iff_count]
  intro c
  have := h.count_eq c
  simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
  omega

private theorem matches_single {x y : Card} (h : MatchPair x y) : Matches x [y] :=
  matches_iff.2 ⟨[], y, rfl, h⟩

private theorem res_matches_dump {o : ℕ × ℕ} (ho : o.2 < 3) :
    Matches ((resRole o).card k φ.length) [dumpC k φ.length o.1 o.2] := by
  refine matches_single ?_
  obtain ⟨j, pos⟩ := o
  simp only at ho
  have : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp [MatchPair, IsRed, resRole, dumpC, Role.card, r1C, r2C, r3C, d1C, d2C, d3C]

private theorem dump_mem_ids {o : ℕ × ℕ} (ho : o ∈ occ φ.length) :
    PileId.dump o.1 o.2 ∈ ids k φ.length := by
  rw [mem_ids]; exact occ_lt ho

/- In a tracked tableau, move a suffix of distinct occurrence resources off a nonempty base of
an indexed literal pile, each to the pile initially holding just its dump card. -/
private theorem dig {i : ℕ} {σ : Bool} (hlid : PileId.lit i σ ∈ ids k φ.length) :
    ∀ (L : List (ℕ × ℕ)) (f : PileId → List Card) (R : List Card) (base : List Card),
      Track k φ f R → base ≠ [] → L.Nodup → (∀ o ∈ L, o ∈ occ φ.length) →
      f (.lit i σ) = base ++ L.map (fun o => (resRole o).card k φ.length) →
      (∀ o ∈ L, f (.dump o.1 o.2) = [dumpC k φ.length o.1 o.2]) →
      ∃ g, Reach k φ f g ∧ Track k φ g R ∧ g (.lit i σ) = base ∧
        (∀ o ∈ L, g (.dump o.1 o.2) =
          [dumpC k φ.length o.1 o.2, (resRole o).card k φ.length]) ∧
        (∀ id, id ≠ .lit i σ → (∀ o ∈ L, id ≠ .dump o.1 o.2) → g id = f id) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro f R base hT _ _ _ hf _
    exact ⟨f, Reach.refl' f, hT, by simpa using hf, by simp, fun _ _ _ => rfl⟩
  | append_singleton L o ih =>
    intro f R base hT hb hnd hocc hf hdump
    have ho : o ∈ occ φ.length := hocc o (by simp)
    have hdid := dump_mem_ids (k := k) ho
    have hne : PileId.lit i σ ≠ .dump o.1 o.2 := by simp
    have hfo : f (.lit i σ) = (base ++ L.map (fun o => (resRole o).card k φ.length)) ++
        [(resRole o).card k φ.length] := by rw [hf]; simp
    have hd0 := hdump o (by simp)
    obtain ⟨hr₁, hT₁⟩ := step_onto hT hlid hdid hne hfo (by simp [hb])
      (by rw [hd0]; exact res_matches_dump (occ_lt ho).2)
    set f₁ := Function.update (Function.update f (.lit i σ)
      (base ++ L.map (fun o => (resRole o).card k φ.length))) (.dump o.1 o.2)
      (f (.dump o.1 o.2) ++ [(resRole o).card k φ.length]) with hf₁
    have hnd' := (List.nodup_append.1 hnd)
    have hoL : o ∉ L := fun h => hnd'.2.2 o h o (by simp) rfl
    have hf₁lit : f₁ (.lit i σ) = base ++ L.map (fun o => (resRole o).card k φ.length) := by
      rw [hf₁, Function.update_of_ne hne, Function.update_self]
    have hf₁dump : ∀ o' ∈ L, f₁ (.dump o'.1 o'.2) = [dumpC k φ.length o'.1 o'.2] := by
      intro o' ho'
      have h1 : PileId.dump o'.1 o'.2 ≠ .dump o.1 o.2 := by
        intro h; simp only [PileId.dump.injEq] at h
        exact hoL (by rw [show o = o' from Prod.ext h.1.symm h.2.symm]; exact ho')
      rw [hf₁, Function.update_of_ne h1, Function.update_of_ne (by simp)]
      exact hdump o' (by simp [ho'])
    obtain ⟨g, hr₂, hT₂, hglit, hgdump, hgrest⟩ := ih f₁ R base hT₁ hb hnd'.1
      (fun o' ho' => hocc o' (by simp [ho'])) hf₁lit hf₁dump
    refine ⟨g, hr₁.trans' hr₂, hT₂, hglit, fun o' ho' => ?_, fun id hid hidL => ?_⟩
    · rcases List.mem_append.1 ho' with ho' | ho'
      · exact hgdump o' ho'
      · rw [mem_singleton] at ho'; subst ho'
        rw [hgrest _ (Ne.symm hne) fun o'' ho'' h => hoL (by
          simp only [PileId.dump.injEq] at h
          rw [show o' = o'' from Prod.ext h.1 h.2]; exact ho''),
          hf₁, Function.update_self, hd0]
        rfl
    · rw [hgrest id hid fun o' ho' => hidL o' (by simp [ho']), hf₁,
        Function.update_of_ne (hidL o (by simp)), Function.update_of_ne hid]

private theorem occL_disjoint {i i' : ℕ} {σ σ' : Bool} {o : ℕ × ℕ} (h : o ∈ occL φ i σ)
    (h' : o ∈ occL φ i' σ') : i = i' ∧ σ = σ' := by
  have e := (mem_filter.1 h).2
  have e' := (mem_filter.1 h').2
  simp only [decide_eq_true_eq] at e e'
  rw [e] at e'
  simp only [Prod.mk.injEq] at e'
  exact e'

private theorem top_matches_sink {i : ℕ} {σ : Bool} :
    Matches (topC k φ.length i σ) [sC k φ.length i] :=
  matches_single (by cases σ <;> simp [MatchPair, IsRed, topC, pC, qC, sC])

private theorem top_matches_twin {i : ℕ} {σ : Bool} :
    Matches (topC k φ.length i σ) [stC k φ.length i] :=
  matches_single (by cases σ <;> simp [MatchPair, IsRed, topC, pC, qC, stC])

private theorem pile0_lit_split (i : ℕ) (σ : Bool) :
    pile0 k φ (.lit i σ) = ([inertC k φ.length (2 * i + if σ then 0 else 1)] ++
      (occL φ i σ).map fun o => (resRole o).card k φ.length) ++ [topC k φ.length i σ] := by
  rw [pile0_lit]; rfl

private theorem nodup_occ {m : ℕ} : (occ m).Nodup := by
  rw [occ, nodup_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  rw [List.pairwise_reverse]
  refine List.pairwise_lt_range.imp fun {a b} hab => List.disjoint_left.2 fun {c} hc hc' => ?_
  simp only [mem_cons, not_mem_nil, or_false] at hc hc'
  rcases hc with rfl | rfl | rfl <;> rcases hc' with h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

/- In a tracked tableau, move the top of an intact literal pile onto a separate matching
singleton target distinct from its dumps, then dig the pile using the singleton dumps. -/
private theorem top_and_dig {i : ℕ} {σ : Bool} (hlid : PileId.lit i σ ∈ ids k φ.length)
    {target : PileId} (htid : target ∈ ids k φ.length) {base : Card}
    (hmatch : Matches (topC k φ.length i σ) [base])
    (htne : ∀ o ∈ occL φ i σ, target ≠ .dump o.1 o.2) (htl : target ≠ .lit i σ)
    {f : PileId → List Card} {R : List Card} (hT : Track k φ f R)
    (hf : f (.lit i σ) = pile0 k φ (.lit i σ)) (ht : f target = [base])
    (hd : ∀ o ∈ occL φ i σ, f (.dump o.1 o.2) = [dumpC k φ.length o.1 o.2]) :
    ∃ g, Reach k φ f g ∧ Track k φ g R ∧
      g (.lit i σ) = [inertC k φ.length (2 * i + if σ then 0 else 1)] ∧
      g target = [base, topC k φ.length i σ] ∧
      (∀ o ∈ occL φ i σ, g (.dump o.1 o.2) =
        [dumpC k φ.length o.1 o.2, (resRole o).card k φ.length]) ∧
      (∀ id, id ≠ .lit i σ → id ≠ target → (∀ o ∈ occL φ i σ, id ≠ .dump o.1 o.2) →
        g id = f id) := by
  have hfa : f (.lit i σ) = ([inertC k φ.length (2 * i + if σ then 0 else 1)] ++
      (occL φ i σ).map fun o => (resRole o).card k φ.length) ++ [topC k φ.length i σ] := by
    rw [hf, pile0_lit_split]
  obtain ⟨hr₁, hT₁⟩ := step_onto hT hlid htid (Ne.symm htl) hfa (by simp)
    (by rw [ht]; exact hmatch)
  set f₁ := Function.update (Function.update f (.lit i σ)
    ([inertC k φ.length (2 * i + if σ then 0 else 1)] ++
      (occL φ i σ).map fun o => (resRole o).card k φ.length)) target
    (f target ++ [topC k φ.length i σ]) with hf₁
  have hnd : (occL φ i σ).Nodup := List.Nodup.filter _ nodup_occ
  obtain ⟨g, hr₂, hT₂, hglit, hgdump, hgrest⟩ := dig hlid (occL φ i σ) f₁ R
    [inertC k φ.length (2 * i + if σ then 0 else 1)] hT₁ (by simp) hnd
    (fun o ho => mem_occL ho)
    (by rw [hf₁, Function.update_of_ne (Ne.symm htl), Function.update_self])
    (fun o ho => by
      rw [hf₁, Function.update_of_ne (Ne.symm (htne o ho)), Function.update_of_ne (by simp)]
      exact hd o ho)
  refine ⟨g, hr₁.trans' hr₂, hT₂, hglit, ?_, hgdump, fun id h1 h2 h3 => ?_⟩
  · rw [hgrest _ htl htne, hf₁, Function.update_self, ht]; rfl
  · rw [hgrest id h1 h3, hf₁, Function.update_of_ne h2, Function.update_of_ne h1]

/- For distinct listed variables below `k` in a tracked tableau, move the chosen tops off intact
literal piles onto distinct matching singleton targets separate from all literal and occurrence
dump piles, then dig the selected piles using the singleton dumps. -/
private theorem tops_and_dig (a : ℕ → Bool) (tgt : ℕ → PileId) (base : ℕ → Card)
    (htid : ∀ i < k, tgt i ∈ ids k φ.length)
    (hmatch : ∀ i < k, Matches (topC k φ.length i (a i)) [base i])
    (htne : ∀ i < k, ∀ i' < k, ∀ σ, ∀ o ∈ occL φ i' σ, tgt i ≠ .dump o.1 o.2)
    (htl : ∀ i < k, ∀ i' < k, ∀ σ, tgt i ≠ .lit i' σ)
    (htinj : ∀ i < k, ∀ i' < k, tgt i = tgt i' → i = i') :
    ∀ (L : List ℕ) (f : PileId → List Card) (R : List Card),
      Track k φ f R → L.Nodup → (∀ i ∈ L, i < k) →
      (∀ i ∈ L, f (.lit i (a i)) = pile0 k φ (.lit i (a i))) →
      (∀ i ∈ L, f (tgt i) = [base i]) →
      (∀ i ∈ L, ∀ o ∈ occL φ i (a i), f (.dump o.1 o.2) = [dumpC k φ.length o.1 o.2]) →
      ∃ g, Reach k φ f g ∧ Track k φ g R ∧
        (∀ i ∈ L, g (.lit i (a i)) = [inertC k φ.length (2 * i + if a i then 0 else 1)]) ∧
        (∀ i ∈ L, g (tgt i) = [base i, topC k φ.length i (a i)]) ∧
        (∀ i ∈ L, ∀ o ∈ occL φ i (a i), g (.dump o.1 o.2) =
          [dumpC k φ.length o.1 o.2, (resRole o).card k φ.length]) ∧
        (∀ id, (∀ i ∈ L, id ≠ .lit i (a i) ∧ id ≠ tgt i ∧
          ∀ o ∈ occL φ i (a i), id ≠ .dump o.1 o.2) → g id = f id)
  | [], f, R, hT, _, _, _, _, _ =>
    ⟨f, Reach.refl' f, hT, by simp, by simp, by simp, fun _ _ => rfl⟩
  | i :: L, f, R, hT, hnd, hk, hf, ht, hd => by
    rw [nodup_cons] at hnd
    have hi : i < k := hk i (by simp)
    have hlid : PileId.lit i (a i) ∈ ids k φ.length := by rw [mem_ids]; exact hi
    obtain ⟨g₁, hr₁, hT₁, hg₁l, hg₁t, hg₁d, hg₁r⟩ := top_and_dig hlid (htid i hi) (hmatch i hi)
      (htne i hi i hi (a i)) (htl i hi i hi (a i)) hT (hf i (by simp)) (ht i (by simp))
      (hd i (by simp))
    have hiL : ∀ i' ∈ L, i' ≠ i := fun i' hi' h => hnd.1 (h ▸ hi')
    have hlit_ne : ∀ i' ∈ L, PileId.lit i' (a i') ≠ .lit i (a i) := fun i' hi' h => by
      simp only [PileId.lit.injEq] at h; exact hiL i' hi' h.1
    have hdump_ne : ∀ i' ∈ L, ∀ o ∈ occL φ i' (a i'), ∀ o' ∈ occL φ i (a i),
        PileId.dump o.1 o.2 ≠ .dump o'.1 o'.2 := fun i' hi' o ho o' ho' h => by
      simp only [PileId.dump.injEq] at h
      have := occL_disjoint ho (show o ∈ occL φ i (a i) by
        rw [show o = o' from Prod.ext h.1 h.2]; exact ho')
      exact hiL i' hi' this.1
    obtain ⟨g, hr₂, hT₂, hgl, hgt, hgd, hgr⟩ := tops_and_dig a tgt base htid hmatch htne htl
      htinj L g₁ R hT₁ hnd.2 (fun i' hi' => hk i' (by simp [hi']))
      (fun i' hi' => by
        rw [hg₁r _ (hlit_ne i' hi') (Ne.symm (htl i hi i' (hk i' (by simp [hi'])) (a i')))
          (fun o ho h => by cases h)]
        exact hf i' (by simp [hi']))
      (fun i' hi' => by
        have hk' := hk i' (by simp [hi'])
        rw [hg₁r _ (htl i' hk' i hi (a i)) (fun h => hiL i' hi' (htinj i' hk' i hi h))
          (htne i' hk' i hi (a i))]
        exact ht i' (by simp [hi']))
      (fun i' hi' o ho => by
        rw [hg₁r _ (by simp) (Ne.symm (htne i hi i' (hk i' (by simp [hi'])) (a i') o ho))
          (hdump_ne i' hi' o ho)]
        exact hd i' (by simp [hi']) o ho)
    refine ⟨g, hr₁.trans' hr₂, hT₂, ?_, ?_, ?_, ?_⟩
    · intro i' hi'
      rcases mem_cons.1 hi' with rfl | hi'
      · rw [hgr _ fun i'' hi'' => ⟨Ne.symm (hlit_ne i'' hi''), fun h =>
          htl i'' (hk i'' (by simp [hi''])) i' hi (a i') h.symm, fun o ho h => by cases h⟩]
        exact hg₁l
      · exact hgl i' hi'
    · intro i' hi'
      rcases mem_cons.1 hi' with rfl | hi'
      · rw [hgr _ fun i'' hi'' => ⟨fun h => htl i' hi i'' (hk i'' (by simp [hi''])) (a i'') h,
          fun h => hiL i'' hi'' (htinj i'' (hk i'' (by simp [hi''])) i' hi h.symm),
          fun o ho => htne i' hi i'' (hk i'' (by simp [hi''])) (a i'') o ho⟩]
        exact hg₁t
      · exact hgt i' hi'
    · intro i' hi' o ho
      rcases mem_cons.1 hi' with rfl | hi'
      · rw [hgr _ fun i'' hi'' => ⟨by simp, fun h => htne i'' (hk i'' (by simp [hi''])) i' hi
          (a i') o ho h.symm, fun o' ho' h => hdump_ne i'' hi'' o' ho' o ho h.symm⟩]
        exact hg₁d o ho
      · exact hgd i' hi' o ho
    · intro id hid
      rw [hgr id fun i' hi' => hid i' (by simp [hi']),
        hg₁r id (hid i (by simp)).1 (hid i (by simp)).2.1 (hid i (by simp)).2.2]

/-! ### The spades -/

private theorem z_mem_named {m j : ℕ} (hj : j < m) : zC j ∈ named k m :=
  mem_map.2 ⟨.z j, by
    simp only [allRoles, mem_append, mem_flatMap, mem_reverse, mem_range, mem_cons,
      not_mem_nil, or_false]
    exact .inl (.inr ⟨j, hj, .inl rfl⟩), rfl⟩

private theorem guard_mem_named {m i : ℕ} (hi : i < k) : guardC m i ∈ named k m :=
  mem_map.2 ⟨.guard i, by
    simp only [allRoles, mem_append, mem_flatMap, mem_reverse, mem_range, mem_cons,
      not_mem_nil, or_false]
    exact .inl (.inl (.inr ⟨i, hi, .inr (.inr rfl)⟩)), rfl⟩

/- For `FormulaOK k φ`, an initial spade of value at most `φ.length + k` is a `z` or a guard. -/
private theorem low_spade (hφ : FormulaOK k φ) {c : Card}
    (hc : c ∈ ((ids k φ.length).map (pile0 k φ)).flatten) (hs : c.1 = 3)
    (hv : c.2 ≤ φ.length + k) :
    (∃ j < φ.length, c = zC j) ∨ (∃ i < k, c = guardC φ.length i) := by
  have hc' := (flatten_pile0_perm hφ).mem_iff.1 hc
  rcases mem_append.1 hc' with h | h
  · obtain ⟨r, hr, rfl⟩ := mem_map.1 h
    have hv' := mem_allRoles_valid hr
    cases r with
    | z j => exact .inl ⟨j, hv', rfl⟩
    | guard i => exact .inr ⟨i, hv', rfl⟩
    | d3 j => simp only [Role.card, d3C, cv] at hv; omega
    | st i => simp only [Role.card, stC, wv] at hv; omega
    | _ => simp [Role.card, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, pC, qC, sC, inertC] at hs
  · exfalso
    obtain ⟨⟨-, h1, -⟩, hnn⟩ := mem_fillers.1 h
    obtain ⟨s, v⟩ := c
    simp only at hs hv h1
    subst hs
    apply hnn
    by_cases hvm : v ≤ φ.length
    · have := z_mem_named (k := k) (show v - 1 < φ.length by omega)
      rwa [zC, show v - 1 + 1 = v by omega] at this
    · have := guard_mem_named (m := φ.length) (show v - φ.length - 1 < k by omega)
      rwa [guardC, show φ.length + 1 + (v - φ.length - 1) = v by omega] at this

/- For `FormulaOK k φ`, a card in a tracked tableau occurs in the initial tableau and not in the
list of cards on the foundations. -/
private theorem not_removed (hφ : FormulaOK k φ) {f : PileId → List Card} {R : List Card}
    (hT : Track k φ f R) {c : Card} (hc : c ∈ ((ids k φ.length).map f).flatten) :
    c ∈ ((ids k φ.length).map (pile0 k φ)).flatten ∧ c ∉ R := by
  have hnd := hT.nodup_iff.2 (nodup_flatten_pile0 hφ)
  exact ⟨hT.mem_iff.1 (mem_append_left _ hc),
    fun hR => (List.nodup_append.1 hnd).2.2 c hc c hR rfl⟩

/- For `FormulaOK k φ`, if the tracked clock has `z n` on top, `n < φ.length` and precisely the
earlier `z` cards are on the foundations, no lower spade remains after picking up `z n`. -/
private theorem found_z_ok (hφ : FormulaOK k φ) {n : ℕ} (hn : n < φ.length)
    {f : PileId → List Card} (hT : Track k φ f ((List.range n).map zC)) {b'' : List Card}
    (hfc : f .clock = b'' ++ [zC n]) :
    ∀ y ∈ ((ids k φ.length).map (Function.update f .clock b'')).flatten,
      y.1 = (zC n).1 → ¬ y.2 < (zC n).2 := by
  have hclock : PileId.clock ∈ ids k φ.length := by rw [mem_ids]; trivial
  have hT' : Track k φ (Function.update f .clock b'') ((List.range n).map zC ++ [zC n]) := by
    refine Perm.trans ?_ hT
    have h := flatten_found_perm nodup_ids hclock hfc
    rw [List.perm_iff_count]
    intro c
    have := h.count_eq c
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  intro y hy hs hv
  obtain ⟨hy0, hyR⟩ := not_removed hφ hT' hy
  simp only [zC] at hs hv
  rcases low_spade hφ hy0 hs (by omega) with ⟨j', hj', rfl⟩ | ⟨i, hi, rfl⟩
  · simp only [zC] at hv
    apply hyR
    rcases Nat.lt_or_ge j' n with h | h
    · exact mem_append_left _ (mem_map.2 ⟨j', mem_range.2 h, rfl⟩)
    · rw [show j' = n by omega]; simp
  · simp only [guardC] at hv; omega

private theorem reach_congr {f g g' : PileId → List Card} (h : Reach k φ f g)
    (he : ∀ id ∈ ids k φ.length, g id = g' id) : Reach k φ f g' := by
  have : (ids k φ.length).map g = (ids k φ.length).map g' := List.map_congr_left he
  unfold Reach at h ⊢; rwa [← this]

private theorem track_congr {g g' : PileId → List Card} {R : List Card} (h : Track k φ g R)
    (he : ∀ id ∈ ids k φ.length, g id = g' id) : Track k φ g' R := by
  have : (ids k φ.length).map g = (ids k φ.length).map g' := List.map_congr_left he
  unfold Track at h ⊢; rwa [← this]

/-! ### The clauses -/

section Clauses

variable (a : ℕ → Bool)

/- Use position 0 if its literal is true, otherwise position 1 if true, otherwise position 2. -/
private def chosen (φ : List (List (ℕ × Bool))) (j : ℕ) : ℕ :=
  if a (litAt φ (j, 0)).1 = (litAt φ (j, 0)).2 then 0
  else if a (litAt φ (j, 1)).1 = (litAt φ (j, 1)).2 then 1 else 2

/- The card that goes onto the resource at a position. -/
private def visC (k m j pos : ℕ) : Card := if pos = 0 then bC k m j else gC k m j

/- The tableau once the variables are set and the clauses before `n` are played. -/
private def stB (k : ℕ) (φ : List (List (ℕ × Bool))) (n : ℕ) : PileId → List Card
  | .lit i σ => if σ = a i then [inertC k φ.length (2 * i + if σ then 0 else 1)]
      else pile0 k φ (.lit i σ)
  | .gp j => if j < n ∧ chosen a φ j ≠ 0 then
        [inertC k φ.length (2 * k + j), yC k φ.length j, bC k φ.length j]
      else [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j]
  | .dump j pos => [dumpC k φ.length j pos] ++
      (if a (litAt φ (j, pos)).1 = (litAt φ (j, pos)).2 then
        [resC k φ.length j pos] ++
          (if j < n ∧ chosen a φ j = pos then [visC k φ.length j pos] else [])
      else [])
  | .sink i => [sC k φ.length i, topC k φ.length i (a i)]
  | .twin i => [stC k φ.length i, guardC φ.length i]
  | .clock => fillers k φ.length ++ clockFrom k φ.length n

end Clauses

section ClauseStep

variable {a : ℕ → Bool}

private theorem litAt_eq {j pos : ℕ} (hφ : FormulaOK k φ) (hj : j < φ.length) (hpos : pos < 3) :
    litAt φ (j, pos) = φ[j][pos]'(by rw [(hφ _ (getElem_mem hj)).1]; exact hpos) := by
  simp only [litAt]
  rw [getD_eq_getElem _ _ hj, getD_eq_getElem]

/- For `FormulaOK k φ`, a satisfying assignment makes some position below three true in each
clause indexed by `j < φ.length`. -/
private theorem exists_true_pos (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2) {j : ℕ}
    (hj : j < φ.length) : ∃ pos < 3, a (litAt φ (j, pos)).1 = (litAt φ (j, pos)).2 := by
  obtain ⟨l, hl, hal⟩ := hsat _ (getElem_mem hj)
  obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hl
  have h3 := (hφ _ (getElem_mem hj)).1
  exact ⟨pos, by omega, by rw [litAt_eq hφ hj (by omega)]; exact hal⟩

private theorem chosen_true (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2) {j : ℕ}
    (hj : j < φ.length) :
    a (litAt φ (j, chosen a φ j)).1 = (litAt φ (j, chosen a φ j)).2 ∧ chosen a φ j < 3 := by
  obtain ⟨pos, hpos, hT⟩ := exists_true_pos hφ hsat hj
  unfold chosen
  split_ifs with h0 h1
  · exact ⟨h0, by omega⟩
  · exact ⟨h1, by omega⟩
  · refine ⟨?_, by omega⟩
    have : pos = 2 := by
      rcases (show pos = 0 ∨ pos = 1 ∨ pos = 2 by omega) with rfl | rfl | rfl
      · exact absurd hT h0
      · exact absurd hT h1
      · rfl
    subst this; exact hT

end ClauseStep

section ClauseStep2

variable {a : ℕ → Bool}

private theorem stB_dump (n j pos : ℕ) : stB a k φ n (.dump j pos) = [dumpC k φ.length j pos] ++
    (if a (litAt φ (j, pos)).1 = (litAt φ (j, pos)).2 then
      [resC k φ.length j pos] ++
        (if j < n ∧ chosen a φ j = pos then [visC k φ.length j pos] else [])
    else []) := rfl

private theorem stB_gp (n j : ℕ) : stB a k φ n (.gp j) = if j < n ∧ chosen a φ j ≠ 0 then
    [inertC k φ.length (2 * k + j), yC k φ.length j, bC k φ.length j]
    else [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j] := rfl

private theorem stB_clock (n : ℕ) (hn : n < φ.length) :
    stB a k φ n .clock = (fillers k φ.length ++ clockFrom k φ.length (n + 1) ++ [zC n]) ++
      [bC k φ.length n] := by
  simp only [stB, clockFrom_succ hn]; simp

/- **One clause.** For `FormulaOK k φ` and a satisfying assignment, advance the tracked clause
state at `n < φ.length`. Put the blocker on the first resource if chosen; otherwise put `g n` on
the chosen resource and the blocker on `y n`. In both cases send `z n` to the foundations. -/
private theorem clause_step (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2) {n : ℕ}
    (hn : n < φ.length) (hT : Track k φ (stB a k φ n) ((List.range n).map zC)) :
    Reach k φ (stB a k φ n) (stB a k φ (n + 1)) ∧
      Track k φ (stB a k φ (n + 1)) ((List.range (n + 1)).map zC) := by
  have hclock : PileId.clock ∈ ids k φ.length := by rw [mem_ids]; trivial
  have hgid : PileId.gp n ∈ ids k φ.length := by rw [mem_ids]; exact hn
  have hdid : ∀ pos < 3, PileId.dump n pos ∈ ids k φ.length := fun pos hp => by
    rw [mem_ids]; exact ⟨hn, hp⟩
  obtain ⟨hTc, hc3⟩ := chosen_true hφ hsat hn
  have hrange : (List.range (n + 1)).map zC = (List.range n).map zC ++ [zC n] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
  have hF : fillers k φ.length ++ clockFrom k φ.length (n + 1) ≠ [] := fun h =>
    List.ne_nil_of_length_pos (fillers_length_pos (k := k) (φ := φ))
      (List.append_eq_nil_iff.1 h).1
  rcases (show chosen a φ n = 0 ∨ chosen a φ n = 1 ∨ chosen a φ n = 2 by omega) with
    hch | hch12
  · -- the blocker onto the first resource
    rw [hch] at hTc
    have hd0 : stB a k φ n (.dump n 0) = [d1C k φ.length n] ++ [r1C k φ.length n] := by
      simp [stB, hTc, dumpC, resC]
    obtain ⟨hr₁, hT₁⟩ := step_onto hT hclock (hdid 0 (by omega)) (by simp) (stB_clock n hn)
      (by simp) (by rw [hd0]; exact matches_iff.2 ⟨_, _, rfl, by
        simp [MatchPair, IsRed, bC, r1C, cv]⟩)
    set f₁ := Function.update (Function.update (stB a k φ n) .clock
      (fillers k φ.length ++ clockFrom k φ.length (n + 1) ++ [zC n])) (.dump n 0)
      (stB a k φ n (.dump n 0) ++ [bC k φ.length n]) with hf₁
    have hf₁c : f₁ .clock = (fillers k φ.length ++ clockFrom k φ.length (n + 1)) ++ [zC n] := by
      rw [hf₁, Function.update_of_ne (by simp), Function.update_self]
    obtain ⟨hr₂, hT₂⟩ := step_found hT₁ hclock hf₁c hF (found_z_ok hφ hn hT₁ hf₁c)
    rw [← hrange] at hT₂
    have he : ∀ id ∈ ids k φ.length, Function.update f₁ .clock
        (fillers k φ.length ++ clockFrom k φ.length (n + 1)) id = stB a k φ (n + 1) id := by
      intro id _
      rw [hf₁]
      cases id with
      | clock => simp [stB]
      | dump j pos =>
        by_cases hjp : j = n ∧ pos = 0
        · obtain ⟨rfl, rfl⟩ := hjp
          simp [stB, hTc, hch, dumpC, resC, visC]
        · have hne : PileId.dump j pos ≠ .dump n 0 := fun h => hjp (by
            simp only [PileId.dump.injEq] at h; exact h)
          rw [Function.update_of_ne (by simp), Function.update_of_ne hne,
            Function.update_of_ne (by simp), stB_dump, stB_dump]
          by_cases hjn : j = n
          · subst hjn
            have : pos ≠ 0 := fun h => hjp ⟨rfl, h⟩
            simp [hch, Ne.symm this]
          · have : j < n + 1 ↔ j < n := by omega
            simp [this]
      | gp j =>
        rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
          Function.update_of_ne (by simp), stB_gp, stB_gp]
        by_cases hjn : j = n
        · subst hjn; simp [hch]
        · have : j < n + 1 ↔ j < n := by omega
          simp [this]
      | lit i σ => simp [stB]
      | sink i => simp [stB]
      | twin i => simp [stB]
    exact ⟨reach_congr (hr₁.trans' hr₂) he, track_congr hT₂ he⟩
  · -- `g n` onto the resource of the chosen literal, the blocker onto `y n`
    obtain ⟨pos, hch, hpos12⟩ : ∃ pos, chosen a φ n = pos ∧ (pos = 1 ∨ pos = 2) :=
      ⟨_, rfl, hch12⟩
    rw [hch] at hTc
    have hpos0 : pos ≠ 0 := by omega
    have hpid := hdid pos (by omega)
    have hdp : stB a k φ n (.dump n pos) =
        [dumpC k φ.length n pos] ++ [resC k φ.length n pos] := by
      rw [stB_dump, ite_eq_left hTc]; simp
    have hg0 : stB a k φ n (.gp n) = [inertC k φ.length (2 * k + n), yC k φ.length n] ++
        [gC k φ.length n] := by rw [stB_gp]; simp
    obtain ⟨hr₁, hT₁⟩ := step_onto hT hgid hpid (by simp) hg0 (by simp)
      (by rw [hdp]; exact matches_iff.2 ⟨_, _, rfl, by
        rcases hpos12 with rfl | rfl <;> simp [MatchPair, IsRed, gC, resC, r2C, r3C, cv]⟩)
    set f₁ := Function.update (Function.update (stB a k φ n) (.gp n)
      [inertC k φ.length (2 * k + n), yC k φ.length n]) (.dump n pos)
      (stB a k φ n (.dump n pos) ++ [gC k φ.length n]) with hf₁
    have hf₁c : f₁ .clock = (fillers k φ.length ++ clockFrom k φ.length (n + 1) ++ [zC n]) ++
        [bC k φ.length n] := by
      rw [hf₁, Function.update_of_ne (by simp), Function.update_of_ne (by simp), stB_clock n hn]
    have hf₁g : f₁ (.gp n) = [inertC k φ.length (2 * k + n), yC k φ.length n] := by
      rw [hf₁, Function.update_of_ne (by simp), Function.update_self]
    obtain ⟨hr₂, hT₂⟩ := step_onto hT₁ hclock hgid (by simp) hf₁c (by simp)
      (by rw [hf₁g]; exact matches_iff.2 ⟨[inertC k φ.length (2 * k + n)], yC k φ.length n, rfl,
        by simp [MatchPair, IsRed, bC, yC, cv]⟩)
    set f₂ := Function.update (Function.update f₁ .clock
      (fillers k φ.length ++ clockFrom k φ.length (n + 1) ++ [zC n])) (.gp n)
      (f₁ (.gp n) ++ [bC k φ.length n]) with hf₂
    have hf₂c : f₂ .clock = (fillers k φ.length ++ clockFrom k φ.length (n + 1)) ++ [zC n] := by
      rw [hf₂, Function.update_of_ne (by simp), Function.update_self]
    obtain ⟨hr₃, hT₃⟩ := step_found hT₂ hclock hf₂c hF (found_z_ok hφ hn hT₂ hf₂c)
    rw [← hrange] at hT₃
    have he : ∀ id ∈ ids k φ.length, Function.update f₂ .clock
        (fillers k φ.length ++ clockFrom k φ.length (n + 1)) id = stB a k φ (n + 1) id := by
      intro id _
      rw [hf₂, hf₁]
      cases id with
      | clock => simp [stB]
      | dump j p' =>
        by_cases hjp : j = n ∧ p' = pos
        · obtain ⟨rfl, rfl⟩ := hjp
          rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
            Function.update_of_ne (by simp), Function.update_self, hdp, stB_dump,
            ite_eq_left hTc]
          simp [visC, hpos0, hch]
        · have hne : PileId.dump j p' ≠ .dump n pos := fun h => hjp (by
            simp only [PileId.dump.injEq] at h; exact h)
          rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
            Function.update_of_ne (by simp), Function.update_of_ne hne,
            Function.update_of_ne (by simp), stB_dump, stB_dump]
          by_cases hjn : j = n
          · subst hjn
            have : pos ≠ p' := fun h => hjp ⟨rfl, h.symm⟩
            simp [hch, this]
          · have : j < n + 1 ↔ j < n := by omega
            simp [this]
      | gp j =>
        by_cases hjn : j = n
        · subst hjn
          rw [Function.update_of_ne (by simp), Function.update_self,
            Function.update_of_ne (by simp), Function.update_self, stB_gp]
          simp [hch, hpos0]
        · have hjn' : PileId.gp j ≠ .gp n := by simpa using hjn
          rw [Function.update_of_ne (by simp), Function.update_of_ne hjn',
            Function.update_of_ne (by simp), Function.update_of_ne (by simp),
            Function.update_of_ne hjn', stB_gp, stB_gp]
          have : j < n + 1 ↔ j < n := by omega
          simp [this]
      | lit i σ => simp [stB]
      | sink i => simp [stB]
      | twin i => simp [stB]
    exact ⟨reach_congr ((hr₁.trans' hr₂).trans' hr₃) he, track_congr hT₃ he⟩

end ClauseStep2

section Phases

variable {a : ℕ → Bool}

private theorem clauses_all (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2)
    (hT : Track k φ (stB a k φ 0) []) :
    ∀ n ≤ φ.length, Reach k φ (stB a k φ 0) (stB a k φ n) ∧
      Track k φ (stB a k φ n) ((List.range n).map zC)
  | 0, _ => ⟨Reach.refl' _, by simpa using hT⟩
  | n + 1, hn => by
    obtain ⟨hr, hT'⟩ := clauses_all hφ hsat hT n (by omega)
    obtain ⟨hr', hT''⟩ := clause_step hφ hsat (by omega) hT'
    exact ⟨hr.trans' hr', hT''⟩

private theorem mem_occL_iff {i : ℕ} {σ : Bool} {o : ℕ × ℕ} :
    o ∈ occL φ i σ ↔ o ∈ occ φ.length ∧ litAt φ o = (i, σ) := by
  simp [occL]

/- For `FormulaOK k φ`, move the tops chosen by `a` onto their sinks and dig their literal
piles, obtaining the tracked initial clause state. -/
private theorem vars_set (hφ : FormulaOK k φ) :
    Reach k φ (pile0 k φ) (stB a k φ 0) ∧ Track k φ (stB a k φ 0) [] := by
  have hT0 : Track k φ (pile0 k φ) [] := by simp [Track]
  have hsid : ∀ i < k, PileId.sink i ∈ ids k φ.length := fun i hi => by rw [mem_ids]; exact hi
  obtain ⟨g, hr, hT, hgl, hgt, hgd, hgr⟩ := tops_and_dig (k := k) (φ := φ) a (fun i => .sink i)
    (fun i => sC k φ.length i) hsid (fun i _ => top_matches_sink)
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h; rfl) (List.range k) (pile0 k φ) [] hT0 nodup_range
    (fun i hi => mem_range.1 hi) (fun _ _ => rfl) (fun _ _ => by simp [pile0])
    (fun i _ o _ => by simp [pile0])
  have he : ∀ id ∈ ids k φ.length, g id = stB a k φ 0 id := by
    intro id hid
    cases id with
    | lit i σ =>
      have hi : i < k := by simpa using (mem_ids.1 hid)
      by_cases hσ : σ = a i
      · subst hσ; rw [hgl i (mem_range.2 hi)]; simp [stB]
      · rw [hgr _ fun i' _ => ⟨fun h => by
            simp only [PileId.lit.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hσ rfl,
          by simp, fun o _ => by simp⟩]
        simp [stB, hσ]
    | sink i =>
      have hi : i < k := by simpa using (mem_ids.1 hid)
      rw [hgt i (mem_range.2 hi)]; rfl
    | dump j pos =>
      have hjp : j < φ.length ∧ pos < 3 := by simpa using (mem_ids.1 hid)
      have ho : (j, pos) ∈ occ φ.length := occ_mem hjp.1 hjp.2
      rw [stB_dump]
      by_cases hT : a (litAt φ (j, pos)).1 = (litAt φ (j, pos)).2
      · have hik : (litAt φ (j, pos)).1 < k := by simpa using (mem_ids.1 (lit_mem_ids hφ ho))
        have hmem : (j, pos) ∈ occL φ (litAt φ (j, pos)).1 (a (litAt φ (j, pos)).1) :=
          mem_occL_iff.2 ⟨ho, by rw [hT]⟩
        rw [hgd _ (mem_range.2 hik) _ hmem, ite_eq_left hT]
        simp [resC, resRole, Role.card]
        split_ifs <;> simp_all
      · rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o ho' h => by
            simp only [PileId.dump.injEq] at h
            have := (mem_occL_iff.1 ho').2
            rw [show o = (j, pos) from Prod.ext h.1.symm h.2.symm] at this
            exact hT (by rw [this])⟩, ite_eq_right hT]
        simp [pile0]
    | gp j => rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]; simp [stB, pile0]
    | twin i => rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]; simp [stB, pile0]
    | clock =>
      rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]
      simp only [stB]
      rw [pile0_clock_split (k := k) (Nat.zero_le _)]
      simp
  exact ⟨reach_congr hr he, track_congr hT he⟩

end Phases

/-! ### The guards -/

section Guards

variable (a : ℕ → Bool)

/- The tableau after the clauses, once the guards before `n` are on the foundations. -/
private def stG (k : ℕ) (φ : List (List (ℕ × Bool))) (n : ℕ) (id : PileId) : List Card :=
  match id with
  | .twin i => if i < n then [stC k φ.length i] else [stC k φ.length i, guardC φ.length i]
  | _ => stB a k φ φ.length id

variable {a}

private theorem stG_zero : ∀ id, stG a k φ 0 id = stB a k φ φ.length id := by
  intro id; cases id <;> simp [stG, stB]

private theorem guard_step (hφ : FormulaOK k φ) {n : ℕ} (hn : n < k)
    (hT : Track k φ (stG a k φ n)
      ((List.range φ.length).map zC ++ (List.range n).map (guardC φ.length))) :
    Reach k φ (stG a k φ n) (stG a k φ (n + 1)) ∧
      Track k φ (stG a k φ (n + 1))
        ((List.range φ.length).map zC ++ (List.range (n + 1)).map (guardC φ.length)) := by
  have htid : PileId.twin n ∈ ids k φ.length := by rw [mem_ids]; exact hn
  have hfa : stG a k φ n (.twin n) = [stC k φ.length n] ++ [guardC φ.length n] := by
    simp [stG]
  have hrange : (List.range φ.length).map zC ++ (List.range (n + 1)).map (guardC φ.length) =
      ((List.range φ.length).map zC ++ (List.range n).map (guardC φ.length)) ++
        [guardC φ.length n] := by
    rw [List.range_succ, List.map_append, List.map_singleton, append_assoc]
  have hT' : Track k φ (Function.update (stG a k φ n) (.twin n) [stC k φ.length n])
      (((List.range φ.length).map zC ++ (List.range n).map (guardC φ.length)) ++
        [guardC φ.length n]) := by
    refine Perm.trans ?_ hT
    have h := flatten_found_perm nodup_ids htid hfa
    rw [List.perm_iff_count]
    intro c
    have := h.count_eq c
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  obtain ⟨hr, hT₂⟩ := step_found hT htid hfa (by simp) (by
    intro y hy hs hv
    obtain ⟨hy0, hyR⟩ := not_removed hφ hT' hy
    simp only [guardC] at hs hv
    rcases low_spade hφ hy0 hs (by omega) with ⟨j', hj', rfl⟩ | ⟨i, hi, rfl⟩
    · exact hyR (mem_append_left _ (mem_append_left _ (mem_map.2 ⟨j', mem_range.2 hj', rfl⟩)))
    · simp only [guardC] at hv
      apply hyR
      rcases Nat.lt_or_ge i n with h | h
      · exact mem_append_left _ (mem_append_right _ (mem_map.2 ⟨i, mem_range.2 h, rfl⟩))
      · rw [show i = n by omega]; simp)
  rw [← hrange] at hT₂
  have he : ∀ id ∈ ids k φ.length, Function.update (stG a k φ n) (.twin n) [stC k φ.length n] id =
      stG a k φ (n + 1) id := by
    intro id _
    cases id with
    | twin i =>
      by_cases hin : i = n
      · subst hin; simp [stG]
      · rw [Function.update_of_ne (by simpa using hin)]
        simp only [stG]
        have : i < n + 1 ↔ i < n := by omega
        simp [this]
    | _ => rw [Function.update_of_ne (by simp)]; simp [stG]
  exact ⟨reach_congr hr he, track_congr hT₂ he⟩

private theorem guards_all (hφ : FormulaOK k φ)
    (hT : Track k φ (stG a k φ 0) ((List.range φ.length).map zC)) :
    ∀ n ≤ k, Reach k φ (stG a k φ 0) (stG a k φ n) ∧
      Track k φ (stG a k φ n)
        ((List.range φ.length).map zC ++ (List.range n).map (guardC φ.length))
  | 0, _ => ⟨Reach.refl' _, by simpa using hT⟩
  | n + 1, hn => by
    obtain ⟨hr, hT'⟩ := guards_all hφ hT n (by omega)
    obtain ⟨hr', hT''⟩ := guard_step hφ (by omega) hT'
    exact ⟨hr.trans' hr', hT''⟩

end Guards

/-! ### The false literals, the cards `g` left over, and the end -/

section Cleanup

variable (a : ℕ → Bool)

/- The tableau once the false literal piles are dug and the cards `g` of the clauses before
`n` whose first literal is true lie on their second resources. -/
private def stF (k : ℕ) (φ : List (List (ℕ × Bool))) (n : ℕ) : PileId → List Card
  | .lit i σ => [inertC k φ.length (2 * i + if σ then 0 else 1)]
  | .gp j => if chosen a φ j ≠ 0 then
        [inertC k φ.length (2 * k + j), yC k φ.length j, bC k φ.length j]
      else if j < n then [inertC k φ.length (2 * k + j), yC k φ.length j]
      else [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j]
  | .dump j pos => [dumpC k φ.length j pos, resC k φ.length j pos] ++
      (if chosen a φ j = pos then [visC k φ.length j pos]
       else if chosen a φ j = 0 ∧ pos = 1 ∧ j < n then [gC k φ.length j] else [])
  | .sink i => [sC k φ.length i, topC k φ.length i (a i)]
  | .twin i => [stC k φ.length i, topC k φ.length i (!a i)]
  | .clock => fillers k φ.length

variable {a}

private theorem stF_dump (n j pos : ℕ) : stF a k φ n (.dump j pos) =
    [dumpC k φ.length j pos, resC k φ.length j pos] ++
      (if chosen a φ j = pos then [visC k φ.length j pos]
       else if chosen a φ j = 0 ∧ pos = 1 ∧ j < n then [gC k φ.length j] else []) := rfl

private theorem stF_gp (n j : ℕ) : stF a k φ n (.gp j) = if chosen a φ j ≠ 0 then
      [inertC k φ.length (2 * k + j), yC k φ.length j, bC k φ.length j]
    else if j < n then [inertC k φ.length (2 * k + j), yC k φ.length j]
    else [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j] := rfl

/- For `FormulaOK k φ` and a satisfying assignment, the tracked state after all guards permits
moving the false tops onto the sink twins and digging the false literal piles. -/
private theorem false_dug (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2)
    {R : List Card} (hT : Track k φ (stG a k φ k) R) :
    Reach k φ (stG a k φ k) (stF a k φ 0) ∧ Track k φ (stF a k φ 0) R := by
  have htid : ∀ i < k, PileId.twin i ∈ ids k φ.length := fun i hi => by rw [mem_ids]; exact hi
  obtain ⟨g, hr, hT', hgl, hgt, hgd, hgr⟩ := tops_and_dig (k := k) (φ := φ) (fun i => !a i)
    (fun i => .twin i) (fun i => stC k φ.length i) htid (fun i _ => top_matches_twin)
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h; rfl) (List.range k) (stG a k φ k) R hT nodup_range
    (fun i hi => mem_range.1 hi)
    (fun i _ => by simp [stG, stB])
    (fun i hi => by simp [stG, mem_range.1 hi])
    (fun i _ o ho => by
      have := (mem_occL_iff.1 ho).2
      simp only [stG, stB_dump, this]; simp)
  have hres : ∀ j pos, (resRole (j, pos)).card k φ.length = resC k φ.length j pos := by
    intro j pos; unfold resRole resC; split_ifs <;> rfl
  have he : ∀ id ∈ ids k φ.length, g id = stF a k φ 0 id := by
    intro id hid
    cases id with
    | lit i σ =>
      have hi : i < k := by simpa using (mem_ids.1 hid)
      by_cases hσ : σ = a i
      · subst hσ
        rw [hgr _ fun i' _ => ⟨fun h => by
            simp only [PileId.lit.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1
            cases h : a i <;> simp [h] at h2,
          by simp, fun o _ => by simp⟩]
        simp [stG, stB, stF]
      · have : σ = !a i := by cases σ <;> cases h : a i <;> simp_all
        subst this
        rw [hgl i (mem_range.2 hi)]
        simp [stF]
    | twin i =>
      have hi : i < k := by simpa using (mem_ids.1 hid)
      rw [hgt i (mem_range.2 hi)]; rfl
    | dump j pos =>
      have hjp : j < φ.length ∧ pos < 3 := by simpa using (mem_ids.1 hid)
      have ho : (j, pos) ∈ occ φ.length := occ_mem hjp.1 hjp.2
      rw [stF_dump]
      by_cases hTr : a (litAt φ (j, pos)).1 = (litAt φ (j, pos)).2
      · rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o ho' h => by
            simp only [PileId.dump.injEq] at h
            have := (mem_occL_iff.1 ho').2
            rw [show o = (j, pos) from Prod.ext h.1.symm h.2.symm] at this
            rw [this] at hTr; cases h' : a i' <;> simp [h'] at hTr⟩]
        simp only [stG, stB_dump, ite_eq_left hTr]
        by_cases hc : chosen a φ j = pos
        · simp [hc, hjp.1]
        · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc, ite_eq_right (fun h => by omega)]
          simp
      · have hik : (litAt φ (j, pos)).1 < k := by simpa using (mem_ids.1 (lit_mem_ids hφ ho))
        have hmem : (j, pos) ∈ occL φ (litAt φ (j, pos)).1 (!a (litAt φ (j, pos)).1) :=
          mem_occL_iff.2 ⟨ho, Prod.ext rfl (by
            cases h : (litAt φ (j, pos)).2 <;> cases h' : a (litAt φ (j, pos)).1 <;> simp_all)⟩
        rw [hgd _ (mem_range.2 hik) _ hmem]
        have hc : chosen a φ j ≠ pos := fun hc => hTr (by
          have := (chosen_true hφ hsat hjp.1).1; rwa [hc] at this)
        rw [ite_eq_right hc, ite_eq_right (fun h => by omega), hres]
        simp
    | gp j =>
      have hj : j < φ.length := by simpa using (mem_ids.1 hid)
      rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]
      simp only [stG, stB_gp, stF_gp]
      by_cases hc : chosen a φ j = 0 <;> simp [hc, hj]
    | sink i =>
      rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]; simp [stG, stB, stF]
    | clock =>
      rw [hgr _ fun i' _ => ⟨by simp, by simp, fun o _ => by simp⟩]
      simp [stG, stB, stF, clockFrom]
  exact ⟨reach_congr hr he, track_congr hT' he⟩

end Cleanup

section Final

variable {a : ℕ → Bool}

/- In the tracked final phase at `n < φ.length`, advance by placing `g n` on the second resource
when position zero was chosen, and by leaving the tableau unchanged otherwise. -/
private theorem g_step {n : ℕ} (hn : n < φ.length) {R : List Card}
    (hT : Track k φ (stF a k φ n) R) :
    Reach k φ (stF a k φ n) (stF a k φ (n + 1)) ∧ Track k φ (stF a k φ (n + 1)) R := by
  by_cases hc : chosen a φ n = 0
  · have hgid : PileId.gp n ∈ ids k φ.length := by rw [mem_ids]; exact hn
    have hdid : PileId.dump n 1 ∈ ids k φ.length := by rw [mem_ids]; exact ⟨hn, by omega⟩
    have hg : stF a k φ n (.gp n) = [inertC k φ.length (2 * k + n), yC k φ.length n] ++
        [gC k φ.length n] := by rw [stF_gp]; simp [hc]
    have hd : stF a k φ n (.dump n 1) = [dumpC k φ.length n 1, resC k φ.length n 1] := by
      rw [stF_dump]; simp [hc]
    obtain ⟨hr, hT'⟩ := step_onto hT hgid hdid (by simp) hg (by simp)
      (by rw [hd]; exact matches_iff.2 ⟨[dumpC k φ.length n 1], resC k φ.length n 1, rfl, by
        simp [MatchPair, IsRed, gC, resC, r2C, cv]⟩)
    have he : ∀ id ∈ ids k φ.length, Function.update (Function.update (stF a k φ n) (.gp n)
        [inertC k φ.length (2 * k + n), yC k φ.length n]) (.dump n 1)
        (stF a k φ n (.dump n 1) ++ [gC k φ.length n]) id = stF a k φ (n + 1) id := by
      intro id _
      cases id with
      | dump j pos =>
        by_cases hjp : j = n ∧ pos = 1
        · obtain ⟨rfl, rfl⟩ := hjp
          rw [Function.update_self, hd, stF_dump]; simp [hc]
        · have hne : PileId.dump j pos ≠ .dump n 1 := fun h => hjp (by
            simp only [PileId.dump.injEq] at h; exact h)
          rw [Function.update_of_ne hne, Function.update_of_ne (by simp), stF_dump, stF_dump]
          by_cases hjn : j = n
          · subst hjn
            have : pos ≠ 1 := fun h => hjp ⟨rfl, h⟩
            simp [this]
          · have : j < n + 1 ↔ j < n := by omega
            simp [this]
      | gp j =>
        rw [Function.update_of_ne (by simp)]
        by_cases hjn : j = n
        · subst hjn; rw [Function.update_self, stF_gp]; simp [hc]
        · rw [Function.update_of_ne (by simpa using hjn), stF_gp, stF_gp]
          have : j < n + 1 ↔ j < n := by omega
          simp [this]
      | _ => rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
    exact ⟨reach_congr hr he, track_congr hT' he⟩
  · have he : ∀ id ∈ ids k φ.length, stF a k φ n id = stF a k φ (n + 1) id := by
      intro id _
      cases id with
      | dump j pos =>
        rw [stF_dump, stF_dump]
        by_cases hjn : j = n
        · subst hjn; simp [hc]
        · have : j < n + 1 ↔ j < n := by omega
          simp [this]
      | gp j =>
        rw [stF_gp, stF_gp]
        by_cases hjn : j = n
        · subst hjn; simp [hc]
        · have : j < n + 1 ↔ j < n := by omega
          simp [this]
      | _ => rfl
    exact ⟨reach_congr (Reach.refl' _) he, track_congr hT he⟩

private theorem g_all {R : List Card} (hT : Track k φ (stF a k φ 0) R) :
    ∀ n ≤ φ.length, Reach k φ (stF a k φ 0) (stF a k φ n) ∧ Track k φ (stF a k φ n) R
  | 0, _ => ⟨Reach.refl' _, hT⟩
  | n + 1, hn => by
    obtain ⟨hr, hT'⟩ := g_all hT n (by omega)
    obtain ⟨hr', hT''⟩ := g_step (by omega) hT'
    exact ⟨hr.trans' hr', hT''⟩

private theorem sorted_deckDesc (n : ℕ) : SortedPile (deckDesc n) := by
  unfold SortedPile deckDesc
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => by simp, ?_⟩
  rw [List.pairwise_reverse]
  refine List.pairwise_lt_range.imp fun {a b} hab => fun x hx y hy => ?_
  simp only [mem_cons, not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem sorted_fillers : SortedPile (fillers k φ.length) := (sorted_deckDesc _).filter _

/- In the final state, every listed pile has weakly decreasing values from bottom to top. -/
private theorem stF_sorted {id : PileId} (hid : id ∈ ids k φ.length) :
    SortedPile (stF a k φ φ.length id) := by
  cases id with
  | clock => exact sorted_fillers
  | lit i σ => simp [stF, SortedPile]
  | sink i =>
    have : ∀ σ, (topC k φ.length i σ).2 = wv k φ.length i := fun σ => by cases σ <;> rfl
    simp [stF, SortedPile, sC, this]
  | twin i =>
    have : ∀ σ, (topC k φ.length i σ).2 = wv k φ.length i := fun σ => by cases σ <;> rfl
    simp [stF, SortedPile, stC, this]
  | gp j =>
    have hj : j < φ.length := by simpa using (mem_ids.1 hid)
    rw [stF_gp]
    split_ifs <;> simp [SortedPile, inertC, yC, bC, cv, iv] <;> omega
  | dump j pos =>
    have hjp : j < φ.length ∧ pos < 3 := by simpa using (mem_ids.1 hid)
    rw [stF_dump]
    rcases (show pos = 0 ∨ pos = 1 ∨ pos = 2 by omega) with rfl | rfl | rfl <;>
      split_ifs <;> simp [SortedPile, dumpC, resC, visC, d1C, d2C, d3C, r1C, r2C, r3C, bC, gC,
        cv]
    omega

/- **Completeness of the reduction.** If `FormulaOK k φ` and an assignment satisfies every
clause, `task k φ` is feasible. -/
theorem feasible_of_sat (hφ : FormulaOK k φ) (hsat : ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2) :
    FreeCellFeasible (task k φ) := by
  obtain ⟨hr₁, hT₁⟩ := vars_set (a := a) hφ
  obtain ⟨hr₂, hT₂⟩ := clauses_all hφ hsat hT₁ φ.length le_rfl
  have hG : ∀ id ∈ ids k φ.length, stB a k φ φ.length id = stG a k φ 0 id :=
    fun id _ => (stG_zero id).symm
  obtain ⟨hr₃, hT₃⟩ := guards_all hφ (track_congr hT₂ hG) k le_rfl
  obtain ⟨hr₄, hT₄⟩ := false_dug hφ hsat hT₃
  obtain ⟨hr₅, -⟩ := g_all hT₄ φ.length le_rfl
  have hreach : Reach k φ (pile0 k φ) (stF a k φ φ.length) :=
    (((reach_congr (hr₁.trans' hr₂) hG).trans' hr₃).trans' hr₄).trans' hr₅
  refine hreach.trans (sorted_reach_goal _ _ le_rfl ?_ ?_)
  · intro p hp
    obtain ⟨id, hid, rfl⟩ := mem_map.1 hp
    cases id with
    | clock => exact List.ne_nil_of_length_pos fillers_length_pos
    | _ => simp only [stF]; (try split_ifs) <;> simp
  · intro p hp
    obtain ⟨id, hid, rfl⟩ := mem_map.1 hp
    exact stF_sorted hid

end Final

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget
