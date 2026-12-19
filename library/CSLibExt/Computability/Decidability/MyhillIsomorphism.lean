/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Myhill
import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# Myhill's computable isomorphism theorem

Mutual computable injective reductions of predicates on `ℕ` yield a computable bijection
preserving the predicates. Finite matchings grow in both directions. To find a fresh
image, follow the forward reduction and then, if its output is already used, go back along
the matched pair. Remove each such pair from the search list, but keep it in the matching.

Source: Arnold W. Miller, *Lecture Notes in Computability Theory* (December 3, 2008),
Theorem 11.1, pp. 27–30. The finite search here walks through the current matching instead
of through successive applications of the two reductions.
-/

namespace Cslib.Decidability

private abbrev Matching := List (ℕ × ℕ)

private def leftIndex (r : Matching) (a : ℕ) : ℕ := r.findIdx fun p => p.1 == a

private def rightIndex (r : Matching) (b : ℕ) : ℕ := r.findIdx fun p => p.2 == b

private theorem primrec_leftIndex : Primrec₂ leftIndex := by
  change Primrec fun s : Matching × ℕ => s.1.findIdx fun p => p.1 == s.2
  exact Primrec.list_findIdx Primrec.fst
    (Primrec.beq.comp₂ (Primrec.fst.comp Primrec.snd).to₂
      (Primrec.snd.comp Primrec.fst).to₂)

private theorem primrec_rightIndex : Primrec₂ rightIndex := by
  change Primrec fun s : Matching × ℕ => s.1.findIdx fun p => p.2 == s.2
  exact Primrec.list_findIdx Primrec.fst
    (Primrec.beq.comp₂ (Primrec.snd.comp Primrec.snd).to₂
      (Primrec.snd.comp Primrec.fst).to₂)

private theorem primrec_eraseIdx : Primrec₂ (List.eraseIdx : Matching → ℕ → Matching) := by
  change Primrec fun s : Matching × ℕ => s.1.eraseIdx s.2
  apply Primrec.of_eq (Primrec.list_append.comp
    (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst))
  rintro ⟨r, i⟩
  exact (List.eraseIdx_eq_take_drop_succ r i).symm

private def walkStep (f : ℕ → ℕ) (s : Matching × ℕ) : Matching × ℕ :=
  let i := rightIndex s.1 (f s.2)
  (s.1[i]?).casesOn s (fun p => (s.1.eraseIdx i, p.1))

private theorem computable_walkStep {f : ℕ → ℕ} (hf : Computable f) :
    Computable (walkStep f) := by
  let i : Matching × ℕ → ℕ := fun s => rightIndex s.1 (f s.2)
  have hi : Computable i := primrec_rightIndex.to_comp.comp Computable.fst
    (hf.comp Computable.snd)
  have hget : Computable (fun s : Matching × ℕ => s.1[i s]?) :=
    Primrec.list_getElem?.to_comp.comp Computable.fst hi
  exact Computable.option_casesOn hget Computable.id
    (Computable.to₂ (Computable.pair
      (primrec_eraseIdx.to_comp.comp (Computable.fst.comp Computable.fst)
        (hi.comp Computable.fst)) (Computable.fst.comp Computable.snd)))

private def walk (f : ℕ → ℕ) (r : Matching) (a k : ℕ) : ℕ :=
  (((walkStep f)^[k]) (r, a)).2

private theorem computable_walk {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun s : Matching × ℕ => walk f s.1 s.2 s.1.length) := by
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp
      (Computable.fst : Computable (Prod.fst : Matching × ℕ → Matching)))
    Computable.id (Computable.to₂ ((computable_walkStep hf).comp
      (Computable.snd.comp (Computable.snd :
        Computable (Prod.snd : (Matching × ℕ) × (ℕ × (Matching × ℕ)) → ℕ × (Matching × ℕ))))))
  apply Computable.of_eq (Computable.snd.comp hrec)
  rintro ⟨r, a⟩
  change (Nat.rec (motive := fun _ => Matching × ℕ)
    (r, a) (fun _ s => walkStep f s) r.length).2 = walk f r a r.length
  unfold walk
  generalize r.length = k
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih]

/-- In a finite matching the walk finds a fresh endpoint without deciding membership in
`P` or `Q`. The endpoint is the forward image of an original or visited input. -/
private theorem walk_spec {P Q : ℕ → Prop} {f : ℕ → ℕ} (hi : Function.Injective f)
    (hf : ∀ a, P a ↔ Q (f a)) (k : ℕ) (r : Matching) (a : ℕ)
    (hk : r.length ≤ k) (hn : (r.map Prod.fst).Nodup) (ha : a ∉ r.map Prod.fst)
    (hp : ∀ p ∈ r, P p.1 ↔ Q p.2) :
    walk f r a k ∈ a :: r.map Prod.fst ∧
      f (walk f r a k) ∉ r.map Prod.snd ∧ (P a ↔ P (walk f r a k)) := by
  induction k generalizing r a with
  | zero =>
    have hr : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst r
    simp [walk]
  | succ k ih =>
    let i := rightIndex r (f a)
    by_cases h : i < r.length
    · let p := r[i]
      let r' := r.eraseIdx i
      have hperm : List.Perm (p :: r') r := List.getElem_cons_eraseIdx_perm h
      have hpx : p.2 = f a := by
        have hx := List.findIdx_getElem (p := fun p : ℕ × ℕ => p.2 == f a)
          (xs := r) (w := h)
        exact beq_iff_eq.mp hx
      have hsub : r' ⊆ r := fun _ hy => hperm.mem_iff.mp (List.mem_cons_of_mem _ hy)
      have hnodup : (p.1 :: r'.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hn
      have hlen : r'.length ≤ k := by
        have he := hperm.length_eq
        simp only [List.length_cons] at he
        omega
      have hpq : P a ↔ P p.1 := by
        have hpp := hp p (hperm.mem_iff.mp List.mem_cons_self)
        rw [hpx] at hpp
        exact (hf a).trans hpp.symm
      have hw : walk f r a (k + 1) = walk f r' p.1 k := by
        simp only [walk, Function.iterate_succ_apply]
        have hs : walkStep f (r, a) = (r', p.1) := by
          change (r[i]?).casesOn (motive := fun _ => Matching × ℕ)
            (r, a) (fun p => (r.eraseIdx i, p.1)) = _
          rw [List.getElem?_eq_getElem h]
        rw [hs]
      obtain ⟨hm, hb, hiff⟩ := ih r' p.1 hlen (List.nodup_cons.mp hnodup).2
        (List.nodup_cons.mp hnodup).1 (fun q hq => hp q (hsub hq))
      rw [hw]
      refine ⟨List.mem_cons_of_mem _ ((hperm.map Prod.fst).mem_iff.mp hm), ?_, hpq.trans hiff⟩
      intro bad
      have hfresh : walk f r' p.1 k ≠ a := fun e => ha ((hperm.map Prod.fst).mem_iff.mp (e ▸ hm))
      have hb' := (hperm.map Prod.snd).mem_iff.mpr bad
      rcases List.mem_cons.mp hb' with he | he
      · exact hfresh (hi (he.trans hpx))
      · exact hb he
    · have hfix : walkStep f (r, a) = (r, a) := by
        change (r[i]?).casesOn (motive := fun _ => Matching × ℕ)
          (r, a) (fun p => (r.eraseIdx i, p.1)) = _
        rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
      have hwalk : walk f r a (k + 1) = a := by
        unfold walk
        exact congrArg Prod.snd (Function.iterate_fixed hfix _)
      rw [hwalk]
      refine ⟨by simp, ?_, Iff.rfl⟩
      intro hz
      obtain ⟨p, hm, he⟩ := List.mem_map.mp hz
      exact h (List.findIdx_lt_length_of_exists ⟨p, hm, beq_iff_eq.mpr he⟩)

private def Good (P Q : ℕ → Prop) (r : Matching) : Prop :=
  (r.map Prod.fst).Nodup ∧ (r.map Prod.snd).Nodup ∧ ∀ p ∈ r, P p.1 ↔ Q p.2

private theorem leftIndex_lt {r : Matching} {a : ℕ} :
    leftIndex r a < r.length ↔ a ∈ r.map Prod.fst := by
  simp [leftIndex, List.findIdx_lt_length, List.mem_map]

private def addLeft (f : ℕ → ℕ) (r : Matching) (a : ℕ) : Matching :=
  (r[leftIndex r a]?).casesOn ((a, f (walk f r a r.length)) :: r) (fun _ => r)

private theorem computable_addLeft {f : ℕ → ℕ} (hf : Computable f) :
    Computable₂ (addLeft f) := by
  change Computable (fun s : Matching × ℕ => addLeft f s.1 s.2)
  let idx : Matching × ℕ → ℕ := fun s => leftIndex s.1 s.2
  have hi : Computable idx := primrec_leftIndex.to_comp.comp Computable.fst Computable.snd
  have hget : Computable (fun s : Matching × ℕ => s.1[idx s]?) :=
    Primrec.list_getElem?.to_comp.comp Computable.fst hi
  have hnew : Computable (fun s : Matching × ℕ =>
      (s.2, f (walk f s.1 s.2 s.1.length)) :: s.1) :=
    Primrec.list_cons.to_comp.comp (Computable.pair Computable.snd
      (hf.comp (computable_walk hf))) Computable.fst
  exact Computable.option_casesOn hget hnew (Computable.fst.comp Computable.fst).to₂

private theorem addLeft_spec {P Q : ℕ → Prop} {f : ℕ → ℕ}
    (hi : Function.Injective f) (hf : ∀ a, P a ↔ Q (f a)) {r : Matching}
    (hr : Good P Q r) (a : ℕ) :
    Good P Q (addLeft f r a) ∧ r ⊆ addLeft f r a ∧
      a ∈ (addLeft f r a).map Prod.fst := by
  by_cases h : leftIndex r a < r.length
  · have hsame : addLeft f r a = r := by
      unfold addLeft
      rw [List.getElem?_eq_getElem h]
    rw [hsame]
    exact ⟨hr, fun _ hp => hp, leftIndex_lt.mp h⟩
  · have ha : a ∉ r.map Prod.fst := fun hm => h (leftIndex_lt.mpr hm)
    let b := walk f r a r.length
    obtain ⟨_, hb, hab⟩ := walk_spec hi hf r.length r a le_rfl hr.1 ha hr.2.2
    have hnew : addLeft f r a = (a, f b) :: r := by
      unfold addLeft
      rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rw [hnew]
    refine ⟨⟨List.nodup_cons.mpr ⟨ha, hr.1⟩, List.nodup_cons.mpr ⟨hb, hr.2.1⟩, ?_⟩,
      fun _ hp => List.mem_cons_of_mem _ hp, by simp⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hab.trans (hf b)
    · exact hr.2.2 p hp

private def flipMatching (r : Matching) : Matching := r.map Prod.swap

private theorem computable_flipMatching : Computable flipMatching := by
  have h : Primrec (fun r : Matching => r.map Prod.swap) :=
    Primrec.list_map Primrec.id
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact h.to_comp

@[simp] private theorem flipMatching_flipMatching (r : Matching) :
    flipMatching (flipMatching r) = r := by
  simp [flipMatching, List.map_map, Function.comp_def]

private theorem flipMatching_subset {r s : Matching} (h : r ⊆ s) :
    flipMatching r ⊆ flipMatching s := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨q, h hq, rfl⟩

private theorem good_flipMatching {P Q : ℕ → Prop} {r : Matching} (h : Good P Q r) :
    Good Q P (flipMatching r) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [flipMatching, List.map_map, Function.comp_def] using h.2.1
  · simpa [flipMatching, List.map_map, Function.comp_def] using h.1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (h.2.2 q hq).symm

private def extendBoth (f g : ℕ → ℕ) (r : Matching) (n : ℕ) : Matching :=
  flipMatching (addLeft g (flipMatching (addLeft f r n)) n)

private theorem computable_extendBoth {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable₂ (extendBoth f g) := by
  change Computable (fun s : Matching × ℕ => extendBoth f g s.1 s.2)
  exact computable_flipMatching.comp ((computable_addLeft hg).comp
    (computable_flipMatching.comp (computable_addLeft hf)) Computable.snd)

private theorem extendBoth_spec {P Q : ℕ → Prop} {f g : ℕ → ℕ}
    (hif : Function.Injective f) (hig : Function.Injective g)
    (hf : ∀ a, P a ↔ Q (f a)) (hg : ∀ b, Q b ↔ P (g b)) {r : Matching}
    (hr : Good P Q r) (n : ℕ) :
    Good P Q (extendBoth f g r n) ∧ r ⊆ extendBoth f g r n ∧
      n ∈ (extendBoth f g r n).map Prod.fst ∧ n ∈ (extendBoth f g r n).map Prod.snd := by
  have hl := addLeft_spec hif hf hr n
  have hh := addLeft_spec hig hg (good_flipMatching hl.1) n
  have hsub : addLeft f r n ⊆ extendBoth f g r n := by
    simpa only [extendBoth, flipMatching_flipMatching] using flipMatching_subset hh.2.1
  refine ⟨good_flipMatching hh.1, fun _ hm => hsub (hl.2.1 hm), ?_, ?_⟩
  · obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hl.2.2
    exact List.mem_map.mpr ⟨p, hsub hp, hpn⟩
  · simpa [extendBoth, flipMatching, List.map_map, Function.comp_def] using hh.2.2

private def stage (f g : ℕ → ℕ) : ℕ → Matching
  | 0 => []
  | n + 1 => extendBoth f g (stage f g n) n

private theorem computable_stage {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (stage f g) := by
  have hs : Computable₂ (fun (_ : ℕ) (s : ℕ × Matching) => extendBoth f g s.2 s.1) := by
    exact ((computable_extendBoth hf hg).comp
      (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.id (Computable.const []) hs).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change extendBoth f g _ n = extendBoth f g (stage f g n) n
    exact congrArg (fun r => extendBoth f g r n) ih

private theorem stage_good {P Q : ℕ → Prop} {f g : ℕ → ℕ}
    (hif : Function.Injective f) (hig : Function.Injective g)
    (hf : ∀ a, P a ↔ Q (f a)) (hg : ∀ b, Q b ↔ P (g b)) (n : ℕ) :
    Good P Q (stage f g n) := by
  induction n with
  | zero => simp [stage, Good]
  | succ n ih => exact (extendBoth_spec hif hig hf hg ih n).1

private theorem stage_mono {P Q : ℕ → Prop} {f g : ℕ → ℕ}
    (hif : Function.Injective f) (hig : Function.Injective g)
    (hf : ∀ a, P a ↔ Q (f a)) (hg : ∀ b, Q b ↔ P (g b)) {n m : ℕ} (h : n ≤ m) :
    stage f g n ⊆ stage f g m := by
  induction h with
  | refl => exact fun _ hx => hx
  | @step k _ ih =>
    have he := (extendBoth_spec hif hig hf hg (stage_good hif hig hf hg k) k).2.1
    exact fun _ hx => he (ih hx)

private theorem pair_eq_of_key {key : ℕ × ℕ → ℕ} {r : Matching} (hd : (r.map key).Nodup)
    {p q : ℕ × ℕ} (hp : p ∈ r) (hq : q ∈ r) (he : key p = key q) : p = q := by
  induction r with
  | nil => simp at hp
  | cons a r ih =>
    have h := List.nodup_cons.mp (show (key a :: r.map key).Nodup from hd)
    rcases List.mem_cons.mp hp with ep | hpt
    · subst p
      rcases List.mem_cons.mp hq with eq | hqt
      · exact eq.symm
      · have hx : key q ∈ r.map key := List.mem_map.mpr ⟨q, hqt, rfl⟩
        exact (h.1 (he.symm ▸ hx)).elim
    · rcases List.mem_cons.mp hq with eq | hqt
      · subst q
        have hx : key p ∈ r.map key := List.mem_map.mpr ⟨p, hpt, rfl⟩
        exact (h.1 (he ▸ hx)).elim
      · exact ih h.2 hpt hqt

private def entry (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  let r := stage f g (n + 1)
  ((r[leftIndex r n]?).map Prod.snd).getD 0

private theorem computable_entry {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (entry f g) := by
  have hr : Computable (fun n => stage f g (n + 1)) :=
    (computable_stage hf hg).comp Primrec.succ.to_comp
  have hi : Computable (fun n => leftIndex (stage f g (n + 1)) n) :=
    primrec_leftIndex.to_comp.comp hr Computable.id
  exact Computable.option_getD
    (Computable.option_map (Primrec.list_getElem?.to_comp.comp hr hi)
      (Computable.snd.comp Computable.snd).to₂) (Computable.const 0)

private theorem entry_mem {f g : ℕ → ℕ} (n : ℕ)
    (h : n ∈ (stage f g (n + 1)).map Prod.fst) :
    (n, entry f g n) ∈ stage f g (n + 1) := by
  let r := stage f g (n + 1)
  let i := leftIndex r n
  have hi : i < r.length := leftIndex_lt.mpr h
  have he : r[i].1 = n := beq_iff_eq.mp (List.findIdx_getElem (w := hi))
  change (n, ((r[i]?).map Prod.snd).getD 0) ∈ r
  rw [List.getElem?_eq_getElem hi]
  change (n, r[i].2) ∈ r
  rw [← he, Prod.eta]
  exact List.getElem_mem hi

/-- **Myhill's isomorphism theorem, hard direction.** Two predicates on `ℕ` that are
one-one reducible to each other have a computable bijection preserving membership.
Neither predicate is assumed to be recursively enumerable. -/
theorem oneOneEquiv_to_recursiveIsomorphic {P Q : ℕ → Prop} (h : OneOneEquiv P Q) :
    RecursiveIsomorphic P Q := by
  obtain ⟨⟨f, hcf, hif, hf⟩, ⟨g, hcg, hig, hg⟩⟩ := h
  have hc (n : ℕ) := extendBoth_spec hif hig hf hg (stage_good hif hig hf hg n) n
  have he (n : ℕ) : (n, entry f g n) ∈ stage f g (n + 1) := entry_mem n (hc n).2.2.1
  have hm {n m : ℕ} (hle : n ≤ m) := stage_mono hif hig hf hg hle
  refine ⟨entry f g, computable_entry hcf hcg, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    let k := max (a + 1) (b + 1)
    exact congrArg Prod.fst (pair_eq_of_key (stage_good hif hig hf hg k).2.1
      (hm (le_max_left _ _) (he a)) (hm (le_max_right _ _) (he b)) hab)
  · intro b
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show b ∈ (stage f g (b + 1)).map Prod.snd
      from (hc b).2.2.2)
    let k := max (p.1 + 1) (p.2 + 1)
    exact ⟨p.1, congrArg Prod.snd (pair_eq_of_key (stage_good hif hig hf hg k).1
      (hm (le_max_left _ _) (he p.1)) (hm (le_max_right _ _) hp) rfl)⟩
  · intro n
    exact (stage_good hif hig hf hg (n + 1)).2.2 _ (he n)

end Cslib.Decidability

end
