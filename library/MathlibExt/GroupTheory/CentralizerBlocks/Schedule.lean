/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Forcing
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Tactic

/-!
# Scheduling the extensions

Each stage of a sequence of countable groups lists all triples there and
keeps the earlier lists by applying the embeddings. At time `pair i j`
we handle entry `j` from stage `i`. Passing to the direct limit, we can
choose the starting stage after any given finite set has appeared.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

/-- For any two nonidentity elements and a target, there is an embedded
group containing any prescribed finite set in its image, with blocks
whose images contain the respective elements. Either the blocks coincide
or the target lies in the image of the join of their centers. -/
@[expose] public def Scheduled (G : Type) [Group G] : Prop :=
  ∀ u v z : G, u ≠ 1 → v ≠ 1 → ∀ s : Set G, s.Finite →
    ∃ (H : Type) (_ : Group H) (f : H →* G) (M N : Subgroup H),
      Function.Injective f ∧ s ⊆ f.range ∧ Block M ∧ Block N ∧
      u ∈ M.map f ∧ v ∈ N.map f ∧ (M = N ∨ z ∈ (Z M ⊔ Z N).map f)

namespace Schedule

private abbrev Triple (G : Type) := G × G × G

private def send {G H : Type} (f : G → H) (p : Triple G) : Triple H :=
  (f p.1, f p.2.1, f p.2.2)

private def Served {G : Type} [Group G] (p : Triple G) : Prop :=
  p.1 ≠ 1 → p.2.1 ≠ 1 → ∃ M N : Subgroup G,
    Block M ∧ Block N ∧ p.1 ∈ M ∧ p.2.1 ∈ N ∧ (M = N ∨ p.2.2 ∈ Z M ⊔ Z N)

private theorem advance {G : Type} [Group G] [Countable G] (s : System G) (p : Triple G) :
    ∃ (H : Type) (_ : Group H) (_ : Countable H) (_ : System H) (f : G →* H),
      Function.Injective f ∧ Served (send f p) := by
  by_cases done : Served p
  · exact ⟨G, inferInstance, inferInstance, s, MonoidHom.id G, Function.injective_id, done⟩
  have hu : p.1 ≠ 1 := fun e ↦ done fun h ↦ (h e).elim
  have hv : p.2.1 ≠ 1 := fun e ↦ done fun _ h ↦ (h e).elim
  obtain ⟨A, ha, hx⟩ := s.cover _ hu
  obtain ⟨B, hb, hy⟩ := s.cover _ hv
  have hd : A ≠ B := fun he ↦ done fun _ _ ↦ ⟨A, B, ha, hb, hx, hy, Or.inl he⟩
  obtain ⟨H, g, c, t, f, M, N, hi, hm, hn, hM, hN, hz⟩ := s.force ha hb hd p.2.2
  exact ⟨H, g, c, t, f, hi, fun _ _ ↦ ⟨M, N, hm, hn, hM.1 _ hx, hN.1 _ hy, Or.inr hz⟩⟩

private structure Row (n : ℕ) where
  G : Type
  [group : Group G]
  [small : Countable G]
  sys : System G
  entries : ℕ → ℕ → Triple G
  lists : Function.Surjective (entries n)

attribute [local instance] Row.group Row.small

private def Link {n : ℕ} (r : Row n) (t : Row (n + 1)) (f : r.G →* t.G) : Prop :=
  Function.Injective f ∧ Served (send f (r.entries n.unpair.1 n.unpair.2)) ∧
    ∀ i ≤ n, ∀ j, t.entries i j = send f (r.entries i j)

private theorem next_row {n : ℕ} (r : Row n) : ∃ (t : Row (n + 1)) (f : r.G →* t.G),
    Link r t f := by
  obtain ⟨H, g, c, s, f, hi, h⟩ := advance r.sys (r.entries n.unpair.1 n.unpair.2)
  obtain ⟨e, he⟩ := exists_surjective_nat (Triple H)
  let a := fun i j ↦ if i ≤ n then send f (r.entries i j) else e j
  refine ⟨⟨H, s, a, ?_⟩, f, hi, h, ?_⟩
  · simpa [a] using he
  · intro i hi j
    change a i j = _
    simp [a, hi]

-- The transition maps are the iterates of the successive embeddings.
private theorem limit (G : ℕ → Type) [∀ n, Group (G n)]
    (j : ∀ n, G n →* G (n + 1)) (hi : ∀ n, Function.Injective (j n)) :
    ∃ (K : Type) (_ : Group K) (f : ∀ n, G n →* K),
      (∀ n, Function.Injective (f n)) ∧ (∀ n x, f (n + 1) (j n x) = f n x) ∧
      ∀ s : Set K, s.Finite → ∃ n, s ⊆ (f n).range := by
  let step (i k : ℕ) (h : i ≤ k) : G i →* G k :=
    Nat.leRecOn (motive := fun n ↦ G i →* G n) h (fun {n} f ↦ (j n).comp f) (MonoidHom.id _)
  have ev (i k : ℕ) (h : i ≤ k) (x : G i) :
      step i k h x = Nat.leRecOn (motive := G) h (fun {n} ↦ j n) x := by
    induction k, h using Nat.le_induction with
    | base => simp only [step, Nat.leRecOn_self, MonoidHom.id_apply]
    | succ k h ih =>
      unfold step at *
      rw [Nat.leRecOn_succ h, Nat.leRecOn_succ h, MonoidHom.comp_apply, ih]
  let _ : DirectedSystem G (step · · ·) :=
    ⟨fun _ x ↦ by rw [ev, Nat.leRecOn_self],
      fun _ _ _ h k x ↦ by rw [ev, ev, ev, Nat.leRecOn_trans h k]⟩
  let K := DirectLimit G step
  let f (n : ℕ) : G n →* K :=
    { toFun := fun x ↦ ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y ↦ (DirectLimit.mul_def n x y).symm }
  have mono : Monotone (fun n ↦ (f n).range) := by
    rintro i k h _ ⟨x, rfl⟩
    exact ⟨_, DirectLimit.mk_apply (f := step) i k x h⟩
  refine ⟨K, inferInstance, f, ?_, ?_, ?_⟩
  · intro n
    apply DirectLimit.mk_injective step _ n
    intro i k h x y he
    rw [ev, ev] at he
    exact Nat.leRecOn_injective (C := G) h (fun {m} ↦ j m) hi he
  · intro n x
    have h := DirectLimit.mk_apply (f := step) n (n + 1) x (Nat.le_succ n)
    rw [ev, Nat.leRecOn_succ'] at h
    exact h
  · intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨0, Set.empty_subset _⟩
    | @insert a s _ _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨k, x, rfl⟩ := DirectLimit.exists_eq_mk step a
      exact ⟨max i k, Set.insert_subset (mono (le_max_right i k) ⟨x, rfl⟩)
        (fun y hy ↦ mono (le_max_left i k) (hi hy))⟩

private theorem scheduled (r : ∀ n, Row n) (j : ∀ n, (r n).G →* (r (n + 1)).G)
    (h : ∀ n, Link (r n) (r (n + 1)) (j n)) {K : Type} [Group K]
    (f : ∀ n, (r n).G →* K) (hi : ∀ n, Function.Injective (f n))
    (he : ∀ n x, f (n + 1) (j n x) = f n x)
    (hc : ∀ s : Set K, s.Finite → ∃ n, s ⊆ (f n).range) : Scheduled K := by
  have same (i k n : ℕ) (hin : i ≤ n) :
      send (f n) ((r n).entries i k) = send (f i) ((r i).entries i k) ∧
      (f i).range ≤ (f n).range := by
    induction n, hin using Nat.le_induction with
    | base => exact ⟨rfl, le_rfl⟩
    | succ n hn ih =>
      constructor
      · rw [(h n).2.2 i hn k, ← ih.1]
        simp only [send, he]
      · apply ih.2.trans
        rintro _ ⟨x, rfl⟩
        exact ⟨_, he n x⟩
  intro u v z hu hv s hs
  obtain ⟨i, hsub⟩ := hc _ (((hs.insert z).insert v).insert u)
  obtain ⟨⟨a, ha⟩, hsub'⟩ := Set.insert_subset_iff.mp hsub
  obtain ⟨⟨b, hb⟩, hsub''⟩ := Set.insert_subset_iff.mp hsub'
  obtain ⟨⟨c, hc'⟩, hs'⟩ := Set.insert_subset_iff.mp hsub''
  obtain ⟨k, hk⟩ := (r i).lists (a, b, c)
  let n := Nat.pair i k
  have hin : i ≤ n := Nat.left_le_pair i k
  let p := send (j n) ((r n).entries i k)
  have hp : Served p := by
    have h' := (h n).2.1
    rw [show n.unpair = (i, k) from Nat.unpair_pair i k] at h'
    exact h'
  have eq : send (f (n + 1)) p = (u, v, z) := by
    rw [← ha, ← hb, ← hc', ← show send (f i) ((r i).entries i k) =
      (f i a, f i b, f i c) by rw [hk]; rfl, ← (same i k n hin).1]
    simp only [p, send, he]
  obtain ⟨eu, ev, ez⟩ : f (n + 1) p.1 = u ∧ f (n + 1) p.2.1 = v ∧
      f (n + 1) p.2.2 = z := by simpa only [send, Prod.mk.injEq] using eq
  obtain ⟨M, N, hm, hn, hx, hy, hz⟩ := hp
    (fun e ↦ hu (by rw [← eu, e, map_one])) (fun e ↦ hv (by rw [← ev, e, map_one]))
  exact ⟨_, inferInstance, f (n + 1), M, N, hi _, fun _ hy ↦
    (same i k _ (Nat.le_succ_of_le hin)).2 (hs' hy), hm, hn, ⟨_, hx, eu⟩, ⟨_, hy, ev⟩,
    hz.imp_right fun e ↦ ⟨_, e, ez⟩⟩

/-- Every countable group with a system embeds into a group satisfying
the finite-set and triple requirement of `Scheduled`. -/
public theorem embed {G : Type} [Group G] [Countable G] (s : System G) :
    ∃ (K : Type) (_ : Group K) (f : G →* K), Function.Injective f ∧ Scheduled K := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Triple G)
  let start : Row 0 := ⟨G, s, fun _ ↦ e, he⟩
  choose t a ha using fun n (r : Row n) ↦ next_row r
  let r : ∀ n, Row n := Nat.rec (motive := Row) start t
  let j : ∀ n : ℕ, (r n).G →* (r (n + 1)).G := fun n ↦ a n (r n)
  have h (n : ℕ) : Link (r n) (r (n + 1)) (j n) := ha n (r n)
  obtain ⟨K, g, f, hi, he', hc⟩ := limit (fun n ↦ (r n).G) j fun n ↦ (h n).1
  exact ⟨K, g, f 0, hi 0, scheduled r j h f hi he' hc⟩

end Schedule

end MathlibExt.GroupTheory.CentralizerBlocks
