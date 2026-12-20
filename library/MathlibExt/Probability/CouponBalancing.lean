/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CouponCollector
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Option
import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Balancing the probabilities of unequal coupons

One draw may give no coupon. Insertions commute, so a chosen draw can be exposed before all
the others. When one type is more common in every remaining draw, beginning with the other
type is at least as valuable. This comparison also works for nonidentical draw laws.
-/

namespace ProbabilityTheory.CouponCollector

open Finset MeasureTheory

variable {α : Type*} [Fintype α] [DecidableEq α]

private def put (s : Finset α) : Option α → Finset α
  | none => s
  | some i => insert i s

omit [Fintype α] in
private lemma put_comm (s : Finset α) (x y : Option α) : put (put s x) y = put (put s y) x := by
  cases x <;> cases y <;> simp [put, insert_comm]

private def step (p : Option α → ℝ) (v : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ x, p x * v (put s x)

private def run : List (Option α → ℝ) → (Finset α → ℝ) → Finset α → ℝ
  | [], v => v
  | p :: l, v => step p (run l v)

private def goal (c : ℕ) (s : Finset α) : ℝ := if c ≤ s.card then 1 else 0

/-- **Probability of discovering enough different coupons.** For independent draws with
successive nonnegative rows of total mass one, this is the probability of having collected
at least $c$ distinct ordinary types. For arbitrary real weights it is a sum of products,
not necessarily a probability. The null outcome never contributes a type. An empty list
represents zero draws.

Source: E. Anceaume, Y. Busnel, E. Schulte-Geers and B. Sericola, *Optimization results for a
generalized coupon collector problem*,
[§2, pp. 2–3, 6–7](https://arxiv.org/pdf/1504.03878v1#page=3),
for identically distributed draws. The definition here also allows the laws to vary. -/
public def discoveryCDF (laws : List (Option α → ℝ)) (c : ℕ) : ℝ :=
  run laws (goal c) ∅

private lemma step_comm (p q : Option α → ℝ) (v : Finset α → ℝ) :
    step p (step q v) = step q (step p v) := by
  funext s; simp only [step, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
  rw [put_comm]; ring

private lemma bubble (p : Option α → ℝ) (l r : List (Option α → ℝ)) (v : Finset α → ℝ) :
    run (l ++ p :: r) v = step p (run (l ++ r) v) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [List.cons_append, run, ih, step_comm q p]

private lemma run_mono_reward {l : List (Option α → ℝ)} (hl : ∀ p ∈ l, ∀ x, 0 ≤ p x)
    {v : Finset α → ℝ} (hv : Monotone v) : Monotone (run l v) := by
  induction l with
  | nil => exact hv
  | cons p l ih =>
    have mon := ih (fun q h ↦ hl q (List.mem_cons_of_mem _ h))
    intro s t h; apply sum_le_sum; intro o _
    apply mul_le_mul_of_nonneg_left _ (hl p (by simp) o)
    apply mon; cases o <;> first | exact h | exact insert_subset_insert _ h

omit [Fintype α] [DecidableEq α] in
private lemma goal_mono (c : ℕ) : Monotone (goal (α := α) c) := by
  intro s t h; change (if c ≤ s.card then (1 : ℝ) else 0) ≤ if c ≤ t.card then 1 else 0
  have := card_le_card h; split_ifs <;> norm_num; omega

private lemma run_mono {l : List (Option α → ℝ)} (hl : ∀ p ∈ l, ∀ x, 0 ≤ p x) (c : ℕ) :
    Monotone (run l (goal c)) := run_mono_reward hl (goal_mono c)

private abbrev rest (a b : α) := (univ.erase a).erase b

private lemma split_pair (a b : α) (ne : a ≠ b) (h : α → ℝ) :
    ∑ i, h i = (h a + h b) + ∑ i ∈ rest a b, h i := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm, mem_univ b⟩)]
  ring

private lemma expand (p : Option α → ℝ) (v : Finset α → ℝ) (s : Finset α)
    {a b : α} (ne : a ≠ b) : step p v s = p none * v s +
      (p (some a) * v (insert a s) + p (some b) * v (insert b s)) +
      ∑ i ∈ rest a b, p (some i) * v (insert i s) := by
  rw [step, Fintype.sum_option, split_pair a b ne]; simp only [put]; ring

/-- **Reward for the final number of occupied types.** Starting from the set $s$ of types already
seen, give the final count a real reward. For independent draws whose rows are nonnegative and
sum to one, this is the expected reward. A null draw leaves the occupied set unchanged. For
unnormalized weights it is the sum over words of their product weights times the reward.

Source: Adler, Ahn, Karp and Ross, [§5, Theorem 7, pp. 164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10),
for occupied counts in iid allocations. Here the initial set, reward and rows are explicit. -/
public def countReward (laws : List (Option α → ℝ)) (reward : ℕ → ℝ) (s : Finset α) : ℝ :=
  run laws (fun t => reward t.card) s

/-- **Starting with a rarer type favors discovery.** Two distinct types $a,b$ are absent from
the initial set. If $b$ has no larger weight than $a$ in every nonnegative draw row, marking
$b$ as already seen gives at least the reward obtained by marking $a$, for any nondecreasing
reward of the final count. Null draws are allowed; the rows need not be identical or normalized.

Source: Adler, Ahn, Karp and Ross, [§5, proof of Theorem 7, pp. 164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10),
compare occupancies for fixed iid laws. The aligned-row, initially occupied version here allows
arbitrary increasing rewards and specializes to a discovery threshold. -/
public theorem countReward_mark_common_le_mark_rare (a b : α) (ne : a ≠ b)
    (reward : ℕ → ℝ) (mono : Monotone reward) (l : List (Option α → ℝ))
    (hn : ∀ p ∈ l, ∀ x, 0 ≤ p x) (ho : ∀ p ∈ l, p (some b) ≤ p (some a))
    (s : Finset α) (ha : a ∉ s) (hb : b ∉ s) :
    countReward l reward (insert a s) ≤ countReward l reward (insert b s) := by
  unfold countReward
  induction l generalizing s with
  | nil => simp [run, card_insert_of_notMem, ha, hb]
  | cons p l ih =>
    let v := run l (fun t : Finset α => reward t.card)
    have hnl := fun q h ↦ hn q (List.mem_cons_of_mem _ h)
    have hol := fun q h ↦ ho q (List.mem_cons_of_mem _ h)
    have H : v (insert a s) ≤ v (insert b s) := ih hnl hol s ha hb
    have sup : v (insert a s) ≤ v (insert b (insert a s)) :=
      run_mono_reward hnl (fun _ _ h ↦ mono (card_le_card h)) (subset_insert ..)
    have hrest : (∑ i ∈ rest a b, p (some i) * v (insert i (insert a s))) ≤
        ∑ i ∈ rest a b, p (some i) * v (insert i (insert b s)) := by
      apply sum_le_sum; intro i hi
      have hia := ne_of_mem_erase (mem_of_mem_erase hi); have hib := ne_of_mem_erase hi
      rw [insert_comm i a, insert_comm i b]; apply mul_le_mul_of_nonneg_left _ (hn p (by simp) _)
      apply ih hnl hol <;> simp [ha, hb, Ne.symm hia, Ne.symm hib]
    change step p v _ ≤ step p v _
    rw [expand _ _ _ ne, expand _ _ _ ne]
    simp only [insert_idem, insert_comm a b s]
    have pnon := hn p (by simp); have diff := sub_nonneg.mpr (ho p (by simp))
    nlinarith only [hrest, mul_nonneg (pnon none) (sub_nonneg.mpr H),
      mul_nonneg (pnon (some b)) (sub_nonneg.mpr H), mul_nonneg diff (sub_nonneg.mpr sup)]

-- Replacing one draw while keeping all other laws fixed. No probability is moved to or from null.
private lemma replace_one (a b : α) (ne : a ≠ b) (l r : List (Option α → ℝ)) (p q : Option α → ℝ)
    (hn : ∀ w ∈ l ++ r, ∀ x, 0 ≤ w x) (ho : ∀ w ∈ l ++ r, w (some b) ≤ w (some a))
    (h0 : p none = q none) (hrest : ∀ i, i ≠ a → i ≠ b → p (some i) = q (some i))
    (hs : p (some a) + p (some b) = q (some a) + q (some b))
    (hh : q (some a) ≤ p (some a)) (c : ℕ) :
    discoveryCDF (l ++ p :: r) c ≤ discoveryCDF (l ++ q :: r) c := by
  let v := run (l ++ r) (goal c)
  let f (k : ℕ) : ℝ := if c ≤ k then 1 else 0
  have mf : Monotone f := fun i j ij => by dsimp [f]; split_ifs <;> norm_num; omega
  have H := countReward_mark_common_le_mark_rare a b ne f mf (l ++ r) hn ho ∅
    (notMem_empty _) (notMem_empty _)
  change v (insert a ∅) ≤ v (insert b ∅) at H
  unfold discoveryCDF; rw [bubble, bubble]; change step p v _ ≤ step q v _
  rw [expand _ _ _ ne, expand _ _ _ ne, h0]
  have E : (∑ i ∈ rest a b, p (some i) * v (insert i ∅)) =
      ∑ i ∈ rest a b, q (some i) * v (insert i ∅) := by
    apply sum_congr rfl; intro i hi
    rw [hrest _ (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
  rw [E]; nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr H),
    congrArg (· * v (insert b ∅)) hs]

/-- **Simultaneous balancing of independent coupon draws.** Fix two different ordinary types
$a,b$. In every draw, move mass from the more likely $a$ to $b$ without reversing their order,
leaving the null probability and every other type unchanged. For normalized laws the chance of
collecting at least $c$ different types cannot fall. For unnormalized nonnegative rows the same
inequality holds for the word sums. The draw probabilities need not initially be the same.

Source: Anceaume, Busnel, Schulte-Geers and Sericola,
[§2.1, Theorem 1, pp. 3–5](https://arxiv.org/pdf/1504.03878v1#page=3), for identical positive
rows without null draws. The aligned nonidentical rows and zero masses are included here. -/
public theorem discoveryCDF_le_of_balancing (a b : α) (ne : a ≠ b)
    {p q : List (Option α → ℝ)} (c : ℕ)
    (moves : List.Forall₂ (fun v w ↦ (∀ x, 0 ≤ v x) ∧ (∀ x, 0 ≤ w x) ∧ v none = w none ∧
      (∀ i, i ≠ a → i ≠ b → v (some i) = w (some i)) ∧
      v (some a) + v (some b) = w (some a) + w (some b) ∧
      v (some b) ≤ w (some b) ∧ w (some b) ≤ w (some a)) p q) :
    discoveryCDF p c ≤ discoveryCDF q c := by
  suffices aux : ∀ l : List (Option α → ℝ), (∀ v ∈ l, ∀ x, 0 ≤ v x) →
      (∀ v ∈ l, v (some b) ≤ v (some a)) → discoveryCDF (l ++ p) c ≤ discoveryCDF (l ++ q) c by
    simpa using aux [] (by simp) (by simp)
  induction moves with
  | nil => simp
  | @cons v w p q h hrest ih =>
    intro l hnl hol
    obtain ⟨vn, wn, h0, elsewhere, sum, low, ordered⟩ := h
    have orig : ∀ v ∈ p, (∀ x, 0 ≤ v x) ∧ v (some b) ≤ v (some a) := by
      have red : List.Forall₂ (fun z (_ : Option α → ℝ) ↦
          ((∀ x, 0 ≤ z x) ∧ z (some b) ≤ z (some a)) ∧ True) p q :=
        hrest.imp fun z _ rel ↦ ⟨⟨rel.1, by
          linarith [rel.2.2.2.2.1, rel.2.2.2.2.2.1, rel.2.2.2.2.2.2]⟩, trivial⟩
      exact ((List.forall₂_and_left _ _).mp red).1
    refine (replace_one a b ne l p v w (fun z hz ↦ ?_) (fun z hz ↦ ?_) h0 elsewhere sum
      (by linarith) c).trans ?_
    · exact (List.mem_append.mp hz).elim (hnl z) (fun ht ↦ (orig z ht).1)
    · exact (List.mem_append.mp hz).elim (hol z) (fun ht ↦ (orig z ht).2)
    · simpa using ih (l ++ [w]) (by
        intro z hz; rcases List.mem_append.mp hz with h | h
        · exact hnl z h
        · simpa [List.mem_singleton.mp h] using wn) (by
        intro z hz; rcases List.mem_append.mp hz with h | h
        · exact hol z h
        · simpa [List.mem_singleton.mp h] using ordered)

/-- **Discovery by a fixed time for identical draws.** With ordinary masses $p_i$ and null
mass $d$, this is the probability that the time to collect $c$ distinct ordinary types does
not exceed $t$; the masses sum to one for a draw law.

Source: Anceaume et al., [§2.2, pp. 6–7, (10)–(12)](https://arxiv.org/pdf/1504.03878v1#page=7). -/
@[expose] public def iidDiscovery (d : ℝ) (p : α → ℝ) (c t : ℕ) : ℝ :=
  discoveryCDF (List.replicate t (Option.elim' d p)) c

private lemma iid_move (d : ℝ) (hd : 0 ≤ d) {a b : α} (ne : a ≠ b) {p q : α → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hn' : ∀ i, 0 ≤ q i) (same : ∀ i, i ≠ a → i ≠ b → p i = q i)
    (tot : p a + p b = q a + q b) (low : p b ≤ q b) (ord : q b ≤ q a) (c t : ℕ) :
    iidDiscovery d p c t ≤ iidDiscovery d q c t := by
  apply discoveryCDF_le_of_balancing a b ne
  induction t with
  | zero => exact .nil
  | succ t ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact .cons ⟨fun o ↦ by cases o <;> first | exact hd | exact hn _,
      fun o ↦ by cases o <;> first | exact hd | exact hn' _, rfl, same, tot, low, ord⟩ ih

private def replacePair (p : α → ℝ) (a b : α) (x y : ℝ) (i : α) : ℝ :=
  if i = a then x else if i = b then y else p i

private lemma total_pair (p : α → ℝ) {a b : α} (ne : a ≠ b) {x y : ℝ}
    (h : x + y = p a + p b) : ∑ i, replacePair p a b x y i = ∑ i, p i := by
  rw [split_pair a b ne, split_pair a b ne p]; simp only [replacePair, ite_true, Ne.symm ne,
    ite_false, h]; congr 1; apply sum_congr rfl; intro i hi
  simp [ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi]

/-- **Equal masses minimize the coupon collection time.** At fixed null mass and fixed total
ordinary mass, equalizing the ordinary probabilities maximizes the probability of collecting
at least $c$ types by time $t$, simultaneously for every $c$ and $t$. Zero masses are allowed.

Source: Anceaume et al., [§2, Theorems 2–3, pp. 5–8](https://arxiv.org/pdf/1504.03878v1#page=5),
for positive ordinary probabilities. The comparison here includes the boundary. -/
public theorem iidDiscovery_le_equal (d : ℝ) (hd : 0 ≤ d) (p : α → ℝ) (hn : ∀ i, 0 ≤ p i)
    (u : ℝ) (hs : ∑ i, p i = Fintype.card α * u) (c t : ℕ) :
    iidDiscovery d p c t ≤ iidDiscovery d (fun _ : α ↦ u) c t := by
  classical
  let off (v : α → ℝ) := univ.filter (fun i ↦ v i ≠ u)
  suffices aux : ∀ k : ℕ, ∀ v : α → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i = Fintype.card α * u) →
      (off v).card = k → iidDiscovery d v c t ≤ iidDiscovery d (fun _ : α ↦ u) c t by
    exact aux _ p hn hs rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v vn vs size
    by_cases eq : ∀ i, v i = u
    · rw [show v = (fun _ ↦ u) from funext eq]
    have sums : ∑ i, v i = ∑ _ : α, u := by simpa using vs
    obtain ⟨i, hi⟩ := not_forall.mp eq
    have high : ∃ a, u < v a := by
      by_contra! le
      have := sum_lt_sum (fun j _ ↦ le j) ⟨i, mem_univ i, lt_of_le_of_ne (le i) hi⟩
      linarith
    have low : ∃ b, v b < u := by
      by_contra! le
      have := sum_lt_sum (fun j _ ↦ le j) ⟨i, mem_univ i, lt_of_le_of_ne (le i) (Ne.symm hi)⟩
      linarith
    obtain ⟨a, ha⟩ := high; obtain ⟨b, hb⟩ := low
    have ne : a ≠ b := by rintro rfl; linarith
    let δ := min (v a - u) (u - v b)
    have δ0 : 0 ≤ δ := le_min (by linarith) (by linarith)
    have h₁ : δ ≤ v a - u := min_le_left ..
    have h₂ : δ ≤ u - v b := min_le_right ..
    let w := replacePair v a b (v a - δ) (v b + δ)
    have wa : w a = v a - δ := by simp [w, replacePair]
    have wb : w b = v b + δ := by simp [w, replacePair, Ne.symm ne]
    have same (j) (ja : j ≠ a) (jb : j ≠ b) : v j = w j := by simp [w, replacePair, ja, jb]
    have wn (j) : 0 ≤ w j := by
      by_cases ja : j = a
      · rw [ja, wa]; linarith [vn b]
      by_cases jb : j = b
      · rw [jb, wb]; linarith [vn b]
      · rw [← same j ja jb]; exact vn _
    have move := iid_move d hd ne vn wn same (by rw [wa, wb]; ring) (by rw [wb]; linarith)
      (by rw [wa, wb]; linarith) c t
    have sub : off w ⊆ off v := by
      intro j hj; simp only [off, mem_filter, mem_univ, true_and] at hj ⊢
      by_cases ja : j = a
      · rw [ja]; exact ha.ne'
      by_cases jb : j = b
      · rw [jb]; exact hb.ne
      · rw [same j ja jb]; exact hj
    have less : (off w).card < k := by
      rw [← size]; apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩); intro e
      rcases le_total (v a - u) (u - v b) with h | h
      · have hfix : w a = u := by rw [wa]; simp [δ, min_eq_left h]
        have := Finset.ext_iff.mp e a; simp [off, hfix, ha.ne'] at this
      · have hfix : w b = u := by rw [wb]; simp [δ, min_eq_right h]
        have := Finset.ext_iff.mp e b; simp [off, hfix, hb.ne] at this
    exact move.trans (ih _ less w wn ((total_pair v ne (by ring)).trans vs) rfl)

private lemma floor_at_max (d : ℝ) (hd : 0 ≤ d) (p : α → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ i, h ≤ p i) (a : α) (ha : ∀ i, p i ≤ p a) (c t : ℕ) :
    iidDiscovery d (fun i ↦ if i = a then p a + ∑ j ∈ univ.erase a, (p j - h) else h) c t ≤
      iidDiscovery d p c t := by
  classical
  let concentrate (s : Finset α) (i : α) := if i = a then p a + ∑ j ∈ s, (p j - h)
    else if i ∈ s then h else p i
  have chain (s : Finset α) (hs : a ∉ s) : iidDiscovery d (concentrate s) c t ≤
      iidDiscovery d p c t := by
    induction s using Finset.induction_on with
    | empty =>
      have E : concentrate ∅ = p := by funext i; by_cases h : i = a <;> simp [concentrate, h]
      rw [E]
    | @insert b s bs ih =>
      have ne : a ≠ b := fun e ↦ hs (by simp [e])
      have as : a ∉ s := fun e ↦ hs (mem_insert_of_mem e)
      have H := sum_nonneg (s := s) (fun j _ ↦ sub_nonneg.mpr (hf j))
      have non (z : Finset α) (i) : 0 ≤ concentrate z i := by
        dsimp [concentrate]; split_ifs <;> first | exact hh | exact hh.trans (hf i) |
          exact add_nonneg (hh.trans (hf a)) (sum_nonneg fun j _ ↦ sub_nonneg.mpr (hf j))
      refine (iid_move d hd ne (non _) (non _) ?_ ?_ ?_ ?_ c t).trans (ih as)
      · intro j ja jb; simp [concentrate, ja, jb]
      · simp [concentrate, Ne.symm ne, sum_insert bs, bs]; ring
      · simpa [concentrate, Ne.symm ne, bs] using hf b
      · simpa [concentrate, Ne.symm ne, bs] using (ha b).trans (le_add_of_nonneg_right H)
  convert chain (univ.erase a) (by simp) using 2
  funext i; by_cases e : i = a <;> simp [concentrate, e]

private abbrev seen {n : ℕ} (x : Fin n → Option α) := eraseNone (univ.image x)

omit [Fintype α] in
private lemma seen_cons {n : ℕ} (o : Option α) (x : Fin n → Option α) :
    seen (Fin.cons o x) = put (seen x) o := by
  ext i; cases o <;> simp [put, seen, Fin.exists_fin_succ, eq_comm]

private lemma paths (v : Finset α → ℝ) (n : ℕ) (p : Fin n → Option α → ℝ) (s : Finset α) :
    run (List.ofFn p) v s = ∑ x : Fin n → Option α, (∏ i, p i (x i)) * v (s ∪ seen x) := by
  induction n generalizing s with
  | zero => simp [seen, List.ofFn_zero, run]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Option α)
    rw [List.ofFn_succ, run, step, ← e.sum_comp (fun x ↦ (∏ i, p i (x i)) * v (s ∪ seen x)),
      Fintype.sum_prod_type]
    apply sum_congr rfl; intro o _; rw [ih, mul_sum]; apply sum_congr rfl; intro x _
    change _ = (∏ i, p i ((Fin.cons o x : Fin (n + 1) → Option α) i)) * v (s ∪ seen (Fin.cons o x))
    rw [Fin.prod_univ_succ, seen_cons]; simp only [Fin.cons_zero, Fin.cons_succ]
    cases o <;> simp [put, mul_assoc, insert_union, union_insert]

/-- **Finite word formula for discoveries.** Sum the products of the draw weights over words
with at least $c$ distinct non-null letters. For normalized rows this sum is the discovery
probability at the end of the word.

Source: Anceaume et al., [§2, pp. 2–3, (2)–(3)](https://arxiv.org/pdf/1504.03878v1#page=2),
for the multinomial occupancy count of identical draws. The word sum allows unequal rows. -/
public theorem discoveryCDF_eq_sum_words {t : ℕ} (p : Fin t → Option α → ℝ) (c : ℕ) :
    discoveryCDF (List.ofFn p) c = ∑ x : Fin t → Option α,
      if c ≤ (eraseNone (univ.image x)).card then ∏ i, p i (x i) else 0 := by
  simp only [discoveryCDF, paths, empty_union, goal, mul_ite, mul_one, mul_zero, seen]

/-- **Product-measure interpretation of the discovery probability.** For independent draws
with arbitrary finite probability laws, the discovery probability is the measure of the event
that at least $c$ ordinary types occur. Repeated and null draws do not increase the count.

Source: Anceaume et al., [§2, (2)–(3), pp. 2–3](https://arxiv.org/pdf/1504.03878v1#page=2),
identify the event for identical draw laws. The product identity here allows different laws. -/
public theorem discoveryCDF_eq_measureReal [MeasurableSpace (Option α)]
    [MeasurableSingletonClass (Option α)] {t : ℕ} (μ : Fin t → Measure (Option α))
    [∀ i, IsProbabilityMeasure (μ i)] (c : ℕ) :
    discoveryCDF (List.ofFn (fun i x ↦ (μ i).real {x})) c =
      (Measure.pi μ).real {x : Fin t → Option α | c ≤ (eraseNone (univ.image x)).card} := by
  classical
  let good := univ.filter (fun x : Fin t → Option α ↦ c ≤ (seen x).card)
  rw [discoveryCDF_eq_sum_words]
  have eset : {x : Fin t → Option α | c ≤ (seen x).card} = ↑good := by ext; simp [good]
  rw [eset]
  rw [← sum_measureReal_singleton, sum_filter]
  apply sum_congr rfl; intro x _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

private lemma permute_iid (d : ℝ) (p : α → ℝ) (e : Equiv.Perm α) (c t : ℕ) :
    iidDiscovery d (p ∘ e) c t = iidDiscovery d p c t := by
  have h (s : Finset α) : run (List.replicate t (Option.elim' d (p ∘ e))) (goal c) s =
      run (List.replicate t (Option.elim' d p)) (goal c) (s.map e.toEmbedding) := by
    induction t generalizing s with
    | zero => simp [run, goal]
    | succ t ih =>
      simp only [List.replicate_succ, run, step, Fintype.sum_option, put,
        Option.elim'_none, Option.elim'_some, ih, Finset.map_insert, Function.comp_apply]
      congr 1
      exact Equiv.sum_comp e (fun j ↦ p j * run (List.replicate t (Option.elim' d p)) (goal c)
        (insert j (s.map e.toEmbedding)))
  simpa [iidDiscovery, discoveryCDF] using h ∅


/-- **Mixing any two identical-draw coupon probabilities.** Replace the probability vector
by a convex combination of itself and the vector with labels $a,b$ exchanged. For every
mixing parameter in $[0,1]$, every target and every draw horizon, discovery is at least as
likely as before. The two resulting probabilities may exchange their order.

Source: Anceaume et al., [§2.1, Theorem 1, pp. 3–5](https://arxiv.org/pdf/1504.03878v1#page=3),
for positive ordinary probabilities and no null draws. Fixed null mass and zero ordinary
weights are allowed here. -/
public theorem iidDiscovery_le_pair_mix (d : ℝ) (hd : 0 ≤ d) (p : α → ℝ) (hn : ∀ i, 0 ≤ p i)
    (a b : α) (ne : a ≠ b) (r : ℝ) (hr : r ∈ Set.Icc 0 1) (c t : ℕ) :
    iidDiscovery d p c t ≤ iidDiscovery d
      (fun i ↦ r * p i + (1 - r) * p (Equiv.swap a b i)) c t := by
  classical
  let q (i : α) := r * p i + (1 - r) * p (Equiv.swap a b i)
  have qn (i) : 0 ≤ q i := add_nonneg (mul_nonneg hr.1 (hn i))
    (mul_nonneg (sub_nonneg.mpr hr.2) (hn _))
  have qa : q a = r * p a + (1 - r) * p b := by simp [q]
  have qb : q b = r * p b + (1 - r) * p a := by simp [q]
  have same (i) (ia : i ≠ a) (ib : i ≠ b) : p i = q i := by
    dsimp only [q]; rw [Equiv.swap_apply_of_ne_of_ne ia ib]; ring
  have tot : p a + p b = q a + q b := by rw [qa, qb]; ring
  have order (i j : α) (ij : i ≠ j) (sj : ∀ k, k ≠ i → k ≠ j → p k = q k)
      (sum : p i + p j = q i + q j) (lo : p j ≤ q j) (lo' : p j ≤ q i) :
      iidDiscovery d p c t ≤ iidDiscovery d q c t := by
    rcases le_total (q j) (q i) with e | e
    · exact iid_move d hd ij hn qn sj sum lo e c t
    rw [← permute_iid d q (Equiv.swap i j) c t]
    apply iid_move d hd ij hn (fun k ↦ qn _) (fun k ki kj ↦ by
      simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ki kj] using sj k ki kj)
    · simpa [add_comm] using sum
    · simpa using lo'
    · simpa using e
  rcases le_total (p b) (p a) with h | h
  · apply order a b ne same tot <;> first | rw [qa] | rw [qb]
    all_goals nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]
  · apply order b a ne.symm (fun i ib ia ↦ same i ia ib) (by linarith) <;>
      first | rw [qa] | rw [qb]
    all_goals nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h)]

/-- **Concentrating the mass above a floor gives the slowest collection.** Keep the null
mass fixed and put mass $h$ on every ordinary type except one. Give that type all the excess
above $h$. This choice minimizes the probability of discovering $c$ types by time $t$ among
laws with the same total and no ordinary mass below $h$. The exceptional type is arbitrary.

Source: Anceaume et al., [§3, Theorem 4, p. 8](https://arxiv.org/pdf/1504.03878v1#page=8).
The zero-floor case is included here. -/
public theorem iidDiscovery_floor_le (d : ℝ) (hd : 0 ≤ d) (p : α → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ i, h ≤ p i) (a : α) (c t : ℕ) :
    iidDiscovery d (fun i ↦ if i = a then h + ∑ j, (p j - h) else h) c t ≤
      iidDiscovery d p c t := by
  classical
  obtain ⟨m, _, hm⟩ := exists_max_image univ p ⟨a, mem_univ _⟩
  let peak (b i : α) : ℝ := if i = b then h + ∑ j, (p j - h) else h
  have mass : h + ∑ j, (p j - h) = p m + ∑ j ∈ univ.erase m, (p j - h) := by
    rw [← add_sum_erase _ _ (mem_univ m)]; ring
  have bound : iidDiscovery d (peak m) c t ≤ iidDiscovery d p c t := by
    simpa only [peak, mass] using floor_at_max d hd p h hh hf m (fun i ↦ hm i (mem_univ i)) c t
  have eq : peak a = peak m ∘ Equiv.swap a m := by
    funext i; simp only [Function.comp_apply, peak]; congr 1
    exact propext ⟨fun h ↦ h ▸ Equiv.swap_apply_left a m, fun h ↦
      (Equiv.swap a m).injective (h.trans (Equiv.swap_apply_left a m).symm)⟩
  change iidDiscovery d (peak a) c t ≤ _; rw [eq, permute_iid]; exact bound

/-- **Two discoveries in two independent draws.** Sum the probability of first seeing each
ordinary type times the probability that the second draw gives a different ordinary type.
The null outcomes make no contribution, and the two laws may differ. As an identity of
weighted word sums the formula holds for arbitrary real rows.

Source: Anceaume et al., [§2.1, (2)–(3), pp. 2–3](https://arxiv.org/pdf/1504.03878v1#page=3),
for identical draws. The two-law expression is proved here. -/
public theorem discoveryCDF_two_draws (p q : Option α → ℝ) : discoveryCDF [p, q] 2 =
    ∑ i, p (some i) * ((∑ j, q (some j)) - q (some i)) := by
  classical
  have card (i j : α) : (2 ≤ (insert j {i} : Finset α).card) ↔ i ≠ j := by
    by_cases e : i = j
    · simp [e]
    · simp [card_insert_of_notMem, Ne.symm e, e]
  have erase (i : α) : ∑ j, (if i ≠ j then q (some j) else 0) = (∑ j, q (some j)) - q (some i) := by
    have e := add_sum_erase univ (fun j ↦ if i ≠ j then q (some j) else (0 : ℝ)) (mem_univ i)
    rw [← e, ← add_sum_erase univ (fun j ↦ q (some j)) (mem_univ i)]
    simp only [ne_self_iff_false, ite_false, zero_add, add_sub_cancel_left]
    apply sum_congr rfl; intro j hj; simp [Ne.symm (ne_of_mem_erase hj)]
  simp only [discoveryCDF, run, step, Fintype.sum_option, put, goal, insert_empty_eq,
    card_singleton, card_empty, card, Nat.not_ofNat_le_one, (by decide : ¬ (2 : ℕ) ≤ 0),
    ite_false, mul_zero, sum_const_zero, add_zero, zero_add, mul_ite, mul_one, erase]

private lemma two (d : ℝ) (p : α → ℝ) : iidDiscovery d p 2 2 = (∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2 := by
  change discoveryCDF [Option.elim' d p, Option.elim' d p] 2 = _
  rw [discoveryCDF_two_draws]; simp only [Option.elim'_some]
  simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul]; simp only [sq]

/-- **Exact two-draw cost of unequal probabilities.** If $u$ is the mean ordinary mass,
the probability of discovering two distinct types in two draws drops by exactly
$\sum_i(p_i-u)^2$ from the equal-mass value. In particular, equality at this one target
and horizon already forces every ordinary mass to equal $u$. This is a probability loss for
nonnegative rows of total mass one; the identity of word sums holds for any real masses.

Source: Anceaume et al., [§2.1, (3) and Theorem 2](https://arxiv.org/pdf/1504.03878v1#page=3),
give the occupancy law and optimizer. The quadratic difference and equality criterion are
proved here. -/
public theorem iidDiscovery_two_gap (d : ℝ) (p : α → ℝ) (u : ℝ)
    (hs : ∑ i, p i = Fintype.card α * u) :
    iidDiscovery d (fun _ : α ↦ u) 2 2 - iidDiscovery d p 2 2 = ∑ i, (p i - u)^2 ∧
      (iidDiscovery d p 2 2 = iidDiscovery d (fun _ : α ↦ u) 2 2 ↔ ∀ i, p i = u) := by
  classical
  have gap : iidDiscovery d (fun _ : α ↦ u) 2 2 - iidDiscovery d p 2 2 = ∑ i, (p i - u)^2 := by
    rcases isEmpty_or_nonempty α with h | h
    · simp [two]
    have mean : MathlibExt.Probability.FiniteProbability.sampleMean p = u := by
      rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, hs,
        mul_div_cancel_left₀ u (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ) ≠ 0)]
    have dec := MathlibExt.Probability.FiniteProbability.sum_sq_sub_eq_sum_sq_sub_sampleMean_add p 0
    rw [mean] at dec; simp only [sub_zero] at dec
    simp [two, hs]; linarith
  refine ⟨gap, ?_⟩; constructor
  · intro e; rw [e, sub_self] at gap
    intro i
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (p j - u))).1
      gap.symm i (mem_univ i)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp z)
  · intro e; rw [show p = (fun _ ↦ u) from funext e]

/-- **Replacing null outcomes by ordinary coupons.** Keeping the total draw mass fixed,
increase any or all of the ordinary probabilities using mass from the null outcome. The
probability of having at least $c$ distinct ordinary coupons by time $t$ cannot decrease.

Source: Anceaume et al.,
[§2.2, Theorem 3 and (12), pp. 7–8](https://arxiv.org/pdf/1504.03878v1#page=7),
compare an equal-mass law with and without null draws. Arbitrary reassignment of null mass
is proved here. -/
public theorem iidDiscovery_le_of_replacing_null {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {p q : α → ℝ} (hp : ∀ i, 0 ≤ p i) (le : ∀ i, p i ≤ q i)
    (total : d + ∑ i, p i = e + ∑ i, q i) (c t : ℕ) :
    iidDiscovery d p c t ≤ iidDiscovery e q c t := by
  let P := Option.elim' d p; let Q := Option.elim' e q
  have h (s : Finset α) : run (List.replicate t P) (goal c) s ≤
      run (List.replicate t Q) (goal c) s := by
    induction t generalizing s with
    | zero => rfl
    | succ t ih =>
      let v := run (List.replicate t P) (goal c)
      have mon : Monotone v := run_mono (by
        intro w hw x; have eq := List.eq_of_mem_replicate hw; subst w
        cases x <;> first | exact hd | exact hp _) c
      have gain : 0 ≤ ∑ i, (q i - p i) * (v (insert i s) - v s) :=
        sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (le i))
          (sub_nonneg.mpr (mon (subset_insert ..)))
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul] at gain
      simp only [List.replicate_succ, run]
      calc step P v s ≤ step Q v s := by
             simp only [step, P, Q, Fintype.sum_option, put, Option.elim'_none, Option.elim'_some]
             nlinarith only [gain, congrArg (· * v s) total]
           _ ≤ _ := by
             apply sum_le_sum; intro o _; apply mul_le_mul_of_nonneg_left (ih _) _
             cases o <;> first | exact he | exact (hp _).trans (le _)
  exact h ∅

-- The collection time is at most `t` exactly when every type occurs among the first `t` draws.
private lemma collectionTime_le_iff {Ω : Type*} {n : ℕ} (X : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    collectionTime X ω ≤ t ↔ ∀ a, ∃ i < t, X i ω = a := by
  refine (hittingAfter_le_iff (u := fun j ω ↦ (range j).image (fun i ↦ X i ω))
    (s := {univ}) (n := 0) (i := t) (ω := ω)).trans ?_
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_singleton_iff,
    eq_univ_iff_forall, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, h⟩ a
    obtain ⟨i, hi, ha⟩ := h a
    exact ⟨i, hi.trans_le hj, ha⟩
  · exact fun h ↦ ⟨t, le_rfl, h⟩

/-- **Full collection for an independent coupon process.** For independent draws taking
values in $n$ ordinary types, the probability that the collection time is at most $t$ is the
discovery probability for target $n$ using the first $t$ marginal laws and zero null mass.
The draws need not have identical laws.

Source: Anceaume et al., [§2.1, p. 3, before (3)](https://arxiv.org/pdf/1504.03878v1#page=3),
identify the threshold-time event for identical draws. The independent-process form is
proved here. -/
public theorem measureReal_collectionTime_le_eq_discoveryCDF {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {X : ℕ → Ω → Fin n} (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (t : ℕ) :
    μ.real {ω | collectionTime X ω ≤ (t : ℕ∞)} = discoveryCDF
      (List.ofFn fun i : Fin t ↦ Option.elim' 0 (fun k : Fin n ↦ μ.real (X i ⁻¹' {k}))) n := by
  classical
  have := hi.isProbabilityMeasure
  let Y (ω : Ω) (j : Fin t) : Option (Fin n) := some (X j ω)
  let allSeen := univ.filter (fun x : Fin t → Option (Fin n) ↦ n ≤ (seen x).card)
  have cover (ω : Ω) : n ≤ (seen (Y ω)).card ↔ ∀ k, ∃ j < t, X j ω = k := by
    have eq : n ≤ (seen (Y ω)).card ↔ seen (Y ω) = univ := by
      simpa only [card_univ, Fintype.card_fin] using
        (Finset.eq_iff_card_le_of_subset (subset_univ (seen (Y ω))))
    rw [eq]
    simp [Finset.eq_univ_iff_forall, seen, Y, Fin.exists_iff]
  have event : {ω | collectionTime X ω ≤ (t : ℕ∞)} = Y ⁻¹' ↑allSeen := by
    ext ω; simpa [allSeen, collectionTime_le_iff] using (cover ω).symm
  let E (x : Fin t → Option (Fin n)) (j : Fin t) := {k : Fin n | some k = x j}
  have fiber (x : Fin t → Option (Fin n)) :
      Y ⁻¹' {x} = ⋂ j ∈ (univ : Finset (Fin t)), X j ⁻¹' E x j := by
    ext ω; simp [Y, E, funext_iff]
  have hf (x : Fin t → Option (Fin n)) : MeasurableSet (Y ⁻¹' {x}) := by
    rw [fiber]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (hm j) (Set.toFinite (E x j)).measurableSet
  rw [event, ← sum_measureReal_preimage_singleton allSeen (fun x _ ↦ hf x),
    discoveryCDF_eq_sum_words, sum_filter]
  apply sum_congr rfl; intro x _; split
  · rw [measureReal_def, fiber,
      (iIndepFun.precomp Fin.val_injective hi).measure_inter_preimage_eq_mul univ
        (fun j _ ↦ (Set.toFinite (E x j)).measurableSet), ENNReal.toReal_prod]
    apply prod_congr rfl; intro j _; cases e : x j with
    | none => simp [E, e]
    | some k => simp [E, e, measureReal_def]
  · rfl

end ProbabilityTheory.CouponCollector
