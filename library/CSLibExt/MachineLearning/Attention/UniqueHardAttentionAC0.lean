/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.TransformerRecognizers
public import CSLibExt.Computability.Complexity.BoundedDepthCircuits
public import MathlibExt.Data.List.ToChunksUniform

/-!
# Unique-hard-attention transformers recognize languages in non-uniform AC⁰

The language recognized by a generalized unique hard attention transformer (GUHAT) with a fixed
number of layers and of attention heads lies in the non-uniform class `AC0`, once the symbols of
its alphabet are written as bitstrings of one fixed length. The input function may use the
position and the length of the input in any way, and the attention, activation and output
functions are arbitrary. The same holds for unique hard attention transformers (UHAT), whose
pooling function may be masked.

* `encodeWord`, `encodedLanguage`: a word over an alphabet written symbol by symbol as a
  bitstring, and the decision problem on bitstrings that a language over that alphabet gives. For
  an injective encoding by at least one bit per symbol, this problem holds of the encoding of a
  word exactly when the word is in the language (`encodedLanguage_encodeWord`).
* `encodedLanguage_mem_AC0_of_pool_eq`: the result for every generalized transformer whose pooling
  function is a masked unique hard attention function.
* `uniqueHardAttention_encodedLanguage_mem_AC0`: the result for GUHAT and for UHAT.

## The circuits

On words of length $m$, the activations of a layer take at most polynomially many values in $m$:
an initial activation is given by the symbol and the position, and a later one by the activation
and the head outputs of the layer below, which are again activations of that layer. For each
layer, each position and each value there is a circuit that decides whether the activation at the
position is that value. Unique hard attention outputs the activation of the visible position whose
score no visible position exceeds and no earlier visible position reaches
(`maskedUniqueHardPool_eq_iff`), so each layer adds a constant depth to the circuits
(`HasACCircuit`).

## References

* Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention transformers:
  perspectives from circuit complexity", *Trans. Assoc. Comput. Linguist.* 10 (2022), 800–810,
  Theorem 1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.TransformerRecognizer

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

universe u

/-! ### Languages over an alphabet as decision problems on bitstrings -/

/-- **Encoding a word symbol by symbol.** For an encoding of the symbols of an alphabet by
bitstrings of length $s$, the encoding of a word $w_1 \cdots w_m$ is the concatenation of the
encodings of $w_1, \dots, w_m$. -/
def encodeWord {α : Type*} {s : ℕ} (enc : α → Fin s → Bool) (w : List α) : List Bool :=
  w.flatMap fun a => List.ofFn (enc a)

open Classical in
/-- **Encoded language.** For an encoding of the symbols of an alphabet by bitstrings of length $s$
and a language $L$ over the alphabet, the decision problem that holds of a bitstring exactly when
it is the encoding of some word of $L$. -/
noncomputable def encodedLanguage {α : Type*} {s : ℕ} (enc : α → Fin s → Bool)
    (L : Set (List α)) : DecisionProblem :=
  fun x => decide (∃ w ∈ L, encodeWord enc w = x)

/-- If every symbol is encoded by $s$ bits, a word of length $m$ is encoded by $m s$ bits. This is
`List.length_flatMap_of_const_length` for the blocks of the encoding. -/
@[simp] theorem length_encodeWord {α : Type*} {s : ℕ} (enc : α → Fin s → Bool) (w : List α) :
    (encodeWord enc w).length = w.length * s :=
  (List.length_flatMap_of_const_length (fun a => List.ofFn (enc a)) w
    fun _ _ => List.length_ofFn).trans (Nat.mul_comm s w.length)

/-- **Encoded languages decide membership.** If distinct symbols have distinct encodings of length
$s \ge 1$, then the encoded language of $L$ holds of the encoding of a word $w$ if and only if
$w \in L$. Distinct words have distinct encodings by `List.eq_of_flatten_eq_of_length_eq`. -/
theorem encodedLanguage_encodeWord {α : Type*} {s : ℕ} {enc : α → Fin s → Bool}
    (henc : Function.Injective enc) (hs : 0 < s) (L : Set (List α)) (w : List α) :
    encodedLanguage enc L (encodeWord enc w) = true ↔ w ∈ L := by
  have hinj : Function.Injective (encodeWord enc) := fun v w h =>
    List.map_injective_iff.mpr (List.ofFn_injective.comp henc)
      (List.eq_of_flatten_eq_of_length_eq hs _ _ (by simp) (by simp)
        (by simpa only [encodeWord, List.flatMap_def, Function.comp_def] using h))
  simp only [encodedLanguage, decide_eq_true_eq]
  exact ⟨fun ⟨v, hv, h⟩ => hinj h ▸ hv, fun h => ⟨w, h, rfl⟩⟩

/-! ### Unique hard attention as a first-order condition -/

/-- **Unique hard attention as a first-order condition.** The masked unique hard attention function
at position $i$ outputs $b$ on activations $y$ and scores $a$ if and only if some position $j$
visible from $i$ has $y_j = b$ and satisfies, for every position $j'$ visible from $i$,
$a_{j'} \le a_j$ and, when $j' < j$, $a_{j'} < a_j$. -/
theorem maskedUniqueHardPool_eq_iff {A : Type*} {μ : PoolMask} {n : ℕ} {i : Fin (n + 1)}
    {y : Fin (n + 1) → A} {a : Fin (n + 1) → ℝ} {b : A} :
    maskedUniqueHardPool μ n i y a = b ↔ ∃ j ∈ μ.visible i, y j = b ∧
      ∀ j' ∈ μ.visible i, a j' ≤ a j ∧ (j' < j → a j' < a j) := by
  have hne := bestPositions_nonempty ⟨i, μ.mem_visible_self i⟩ a
  have hmem : ∀ j, j ∈ bestPositions (μ.visible i) a ↔
      j ∈ μ.visible i ∧ ∀ j' ∈ μ.visible i, a j' ≤ a j := by
    intro j
    unfold bestPositions
    rw [Finset.mem_filter]
  have key : ∀ j, (bestPositions (μ.visible i) a).min' hne = j ↔
      j ∈ μ.visible i ∧ ∀ j' ∈ μ.visible i, a j' ≤ a j ∧ (j' < j → a j' < a j) := by
    intro j
    rw [Finset.min'_eq_iff, hmem]
    constructor
    · rintro ⟨⟨hj, hmax⟩, hmin⟩
      refine ⟨hj, fun j' hj' => ⟨hmax j' hj', fun hlt => lt_of_not_ge fun hge => ?_⟩⟩
      exact absurd (hmin j' ((hmem j').mpr ⟨hj', fun k hk => (hmax k hk).trans hge⟩))
        (not_le.mpr hlt)
    · rintro ⟨hj, h⟩
      refine ⟨⟨hj, fun j' hj' => (h j' hj').1⟩, fun j' hj' => not_lt.mp fun hlt => ?_⟩
      obtain ⟨hv, hmax⟩ := (hmem j').mp hj'
      exact absurd (hmax j hj) (not_le.mpr ((h j' hv).2 hlt))
  change y ((bestPositions (μ.visible i) a).min' hne) = b ↔ _
  constructor
  · intro h
    obtain ⟨hj, hbest⟩ := (key _).mp rfl
    exact ⟨_, hj, h, hbest⟩
  · rintro ⟨j, hj, rfl, hbest⟩
    rw [(key j).mpr ⟨hj, hbest⟩]

/-! ### The circuits, layer by layer -/

section Layers

variable {α A : Type*} {K H : ℕ}

private theorem activations_succ (T : GeneralizedTransformer α A K H) {k : ℕ} (hk : k < K) {m : ℕ}
    (x : Fin (m + 1) → Option α) (i : Fin (m + 1)) :
    T.activations x (k + 1) i = T.act ⟨k, hk⟩ (T.activations x k i) fun h =>
      T.pool m i (T.activations x k) fun j =>
        T.score ⟨k, hk⟩ h (T.activations x k i) (T.activations x k j) := by
  rw [GeneralizedTransformer.activations, dite_eq_left hk]

/-- The size bound for deciding the output of one head at one position, for `M` positions, `N`
activation values and circuits of size `s` for the layer below. -/
private def headSize (M N s : ℕ) : ℕ :=
  M * (2 * (s + (M * N * (s + 1) + 1)) + 1) + 1

/-- The size bound for deciding one activation of the next layer, for `H` heads, `M` positions, `N`
activation values and circuits of size `s` for the layer below. -/
private def layerSize (H M N s : ℕ) : ℕ :=
  N * N ^ H * (2 * (s + (H * headSize M N s + 1)) + 1) + 1

private theorem layerSize_mono (H M s : ℕ) {N N' : ℕ} (h : N ≤ N') :
    layerSize H M N s ≤ layerSize H M N' s := by
  unfold layerSize headSize
  gcongr

/-- **One layer.** Let the pooling function of `T` be the unique hard attention function masked by
`μ`, and let `k < K`. Let the input symbols `x z` depend on `n` bits `z`, and suppose that every
activation of layer `k` on `x z` lies in the finite set `V` and that, for every position and
value, a circuit of size at most `s` and depth at most `d` decides whether the activation of layer
`k` at the position is the value. Then for every position and value a circuit of size at most
`layerSize H (m + 1) |V| s` and depth at most `d + 7` decides this for layer `k + 1`. -/
private theorem layer_step {T : GeneralizedTransformer α A K H} {μ : PoolMask}
    (hT : ∀ n i y a, T.pool n i y a = maskedUniqueHardPool μ n i y a)
    {n m s d k : ℕ} (hk : k < K) (x : (Fin n → Bool) → Fin (m + 1) → Option α) {V : Finset A}
    (hV : ∀ z i, T.activations (x z) k i ∈ V)
    (hc : ∀ i v, HasACCircuit s d fun z => T.activations (x z) k i = v)
    (i : Fin (m + 1)) (v : A) :
    HasACCircuit (layerSize H (m + 1) V.card s) (d + 7)
      fun z => T.activations (x z) (k + 1) i = v := by
  classical
  -- head `h` at position `i` outputs `b`, given that the activation at `i` is `u`
  let sees (h : Fin H) (u b : A) (z : Fin n → Bool) : Prop :=
    ∃ j ∈ μ.visible i, T.activations (x z) k j = b ∧
      ∀ q ∈ (Finset.univ ×ˢ V).filter (fun q : Fin (m + 1) × A => q.1 ∈ μ.visible i ∧
        ¬ (T.score ⟨k, hk⟩ h u q.2 ≤ T.score ⟨k, hk⟩ h u b ∧
          (q.1 < j → T.score ⟨k, hk⟩ h u q.2 < T.score ⟨k, hk⟩ h u b))),
        ¬ T.activations (x z) k q.1 = q.2
  have hsees : ∀ h u b, HasACCircuit (headSize (m + 1) V.card s) (d + 4) (sees h u b) := by
    intro h u b
    refine (HasACCircuit.exists_mem (s := 2 * (s + ((m + 1) * V.card * (s + 1) + 1)) + 1)
      (d := d + 3) fun j _ => HasACCircuit.and ((hc j b).mono (by omega) (by omega))
        ((HasACCircuit.forall_mem fun q _ => (hc q.1 q.2).not).mono ?_ le_rfl)).mono ?_ le_rfl
    · refine (Nat.add_le_add_right (Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))) 1).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    · refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have key : ∀ z, T.activations (x z) (k + 1) i = v ↔
      ∃ p ∈ (V ×ˢ Fintype.piFinset fun _ : Fin H => V).filter
        (fun p : A × (Fin H → A) => T.act ⟨k, hk⟩ p.1 p.2 = v),
        T.activations (x z) k i = p.1 ∧ ∀ h ∈ Finset.univ, sees h p.1 (p.2 h) z := by
    intro z
    have hpool : ∀ h b, T.pool m i (T.activations (x z) k) (fun j =>
        T.score ⟨k, hk⟩ h (T.activations (x z) k i) (T.activations (x z) k j)) = b ↔
        sees h (T.activations (x z) k i) b z := by
      intro h b
      rw [hT, maskedUniqueHardPool_eq_iff]
      refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => ?_
      constructor
      · intro H q hq hqv
        obtain ⟨_, hvis, hbad⟩ := Finset.mem_filter.mp hq
        have := H q.1 hvis
        rw [hj, hqv] at this
        exact hbad this
      · intro H j' hj'
        by_contra hbad
        rw [hj] at hbad
        exact H (j', T.activations (x z) k j') (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hV z j'⟩, hj', hbad⟩) rfl
    rw [activations_succ T hk]
    constructor
    · intro hv
      refine ⟨(T.activations (x z) k i, _), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hV z i, Fintype.mem_piFinset.mpr fun h => ?_⟩, hv⟩, rfl,
        fun h _ => (hpool h _).mp rfl⟩
      change T.pool m i _ _ ∈ V
      rw [hT]
      exact hV z _
    · rintro ⟨⟨u, b⟩, hp, rfl, hb⟩
      rw [← (Finset.mem_filter.mp hp).2]
      congr 1
      funext h
      exact (hpool h _).mpr (hb h (Finset.mem_univ h))
  rw [funext fun z => propext (key z)]
  refine (HasACCircuit.exists_mem (s := 2 * (s + (H * headSize (m + 1) V.card s + 1)) + 1)
    (d := d + 6) fun p _ => HasACCircuit.and
    ((hc i p.1).mono (Nat.le_add_right s _) (by omega))
    ((HasACCircuit.forall_mem fun h _ => hsees h p.1 (p.2 h)).mono ?_ le_rfl)).mono ?_ le_rfl
  · rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_add_left _ s
  · refine Nat.add_le_add_right (Nat.mul_le_mul_right _
      ((Finset.card_filter_le _ _).trans_eq ?_)) 1
    rw [Finset.card_product, Fintype.card_piFinset_const]

/-- **All layers.** Let the alphabet be finite, let the pooling function of `T` be the unique hard
attention function masked by `μ`, and let `k ≤ K`. For fixed bounds `s₀` and `d₀` there are a
depth `d` and polynomials `N` and `S` such that, whenever input symbols `x z` at `m + 1` positions
depend on `n` bits `z` and circuits of size at most `s₀` and depth at most `d₀` decide, for every
position and every `σ`, whether the symbol there is `σ`, the activations of layer `k` on `x z`
take at most `N (m + 1)` values, and for every position and value a circuit of size at most
`S (m + 1)` and depth at most `d` decides whether the activation there is that value. -/
private theorem exists_layer_circuits [Finite α] {T : GeneralizedTransformer α A K H}
    {μ : PoolMask} (hT : ∀ n i y a, T.pool n i y a = maskedUniqueHardPool μ n i y a)
    (s₀ d₀ : ℕ) {k : ℕ} (hk : k ≤ K) :
    ∃ (d : ℕ) (N S : Polynomial ℕ), ∀ (n m : ℕ)
      (x : (Fin n → Bool) → Fin (m + 1) → Option α),
      (∀ i σ, HasACCircuit s₀ d₀ fun z => x z i = σ) →
      ∃ V : Finset A, V.card ≤ N.eval (m + 1) ∧ (∀ z i, T.activations (x z) k i ∈ V) ∧
        ∀ i v, HasACCircuit (S.eval (m + 1)) d fun z => T.activations (x z) k i = v := by
  classical
  have : Fintype α := Fintype.ofFinite α
  induction k with
  | zero =>
    refine ⟨d₀ + 1, Polynomial.C (Fintype.card (Option α)) * Polynomial.X,
      Polynomial.C (Fintype.card (Option α) * s₀ + 1), fun n m x hx => ?_⟩
    refine ⟨Finset.univ.image fun p : Option α × Fin (m + 1) =>
      T.input p.1 (p.2.val + 1) (m + 1), ?_, fun z i => ?_, fun i v => ?_⟩
    · refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    · exact Finset.mem_image_of_mem (fun p : Option α × Fin (m + 1) =>
        T.input p.1 (p.2.val + 1) (m + 1)) (Finset.mem_univ (x z i, i))
    · have key : ∀ z, T.activations (x z) 0 i = v ↔
          ∃ σ ∈ Finset.univ.filter fun σ => T.input σ (i.val + 1) (m + 1) = v, x z i = σ := by
        intro z
        rw [GeneralizedTransformer.activations]
        simp
      rw [funext fun z => propext (key z), Polynomial.eval_C]
      exact (HasACCircuit.exists_mem fun σ _ => hx i σ).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) 1) le_rfl
  | succ k ih =>
    obtain ⟨d, N, S, h⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨d + 7, N * N ^ H, N * N ^ H * (2 * (S + (Polynomial.C H * (Polynomial.X * (2 * (S +
      (Polynomial.X * N * (S + 1) + 1)) + 1) + 1) + 1)) + 1) + 1, fun n m x hx => ?_⟩
    obtain ⟨V, hVc, hV, hc⟩ := h n m x hx
    refine ⟨(V ×ˢ Fintype.piFinset fun _ : Fin H => V).image fun p =>
      T.act ⟨k, hk⟩ p.1 p.2, ?_, fun z i => ?_, fun i v => ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Fintype.card_piFinset_const, Polynomial.eval_mul,
        Polynomial.eval_pow]
      gcongr
    · refine Finset.mem_image.mpr ⟨(T.activations (x z) k i, _),
        Finset.mem_product.mpr ⟨hV z i, Fintype.mem_piFinset.mpr fun h => ?_⟩,
        (activations_succ T hk (x z) i).symm⟩
      change T.pool m i _ _ ∈ V
      rw [hT]
      exact hV z _
    · refine ((layer_step hT hk x hV hc i v).mono (layerSize_mono H _ _ hVc) le_rfl).mono
        (le_of_eq ?_) le_rfl
      simp [layerSize, headSize]

end Layers

/-! ### Decoding the input -/

section Decode

variable {α : Type*} {s m : ℕ}

/-- The word read from `m` blocks of `s` bits, followed by the end-of-sequence symbol: position
`i < m` holds a symbol whose encoding is block `i`, and `none` if there is no such symbol. -/
private noncomputable def decode (enc : α → Fin s → Bool) (z : Fin (m * s) → Bool) :
    Fin (m + 1) → Option α :=
  Fin.snoc (α := fun _ => Option α)
    (fun i : Fin m => Function.partialInv enc fun t => z (finProdFinEquiv (i, t))) none

private theorem decode_last (enc : α → Fin s → Bool) (z : Fin (m * s) → Bool) :
    decode enc z (Fin.last m) = none := by
  simp [decode]

private theorem decode_castSucc {enc : α → Fin s → Bool} (henc : Function.Injective enc)
    (z : Fin (m * s) → Bool) (i : Fin m) (a : α) :
    decode enc z i.castSucc = some a ↔ ∀ t, z (finProdFinEquiv (i, t)) = enc a t := by
  rw [decode, Fin.snoc_castSucc, henc.isPartialInv, funext_iff]
  exact forall_congr' fun t => eq_comm

private theorem hasACCircuit_decode [Fintype α] {enc : α → Fin s → Bool}
    (henc : Function.Injective enc) (i : Fin (m + 1)) (σ : Option α) :
    HasACCircuit (Fintype.card α * (2 * s + 2) + (2 * s + 2)) 4
      fun z : Fin (m * s) → Bool => decode enc z i = σ := by
  have hsome : ∀ (i : Fin m) (a : α), HasACCircuit (2 * s + 1) 2
      fun z : Fin (m * s) → Bool => decode enc z i.castSucc = some a := by
    intro i a
    have key : ∀ z : Fin (m * s) → Bool, decode enc z i.castSucc = some a ↔
        ∀ t ∈ Finset.univ, z (finProdFinEquiv (i, t)) = enc a t := by
      intro z
      rw [decode_castSucc henc]
      simp
    rw [funext fun z => propext (key z)]
    refine (HasACCircuit.forall_mem (s := 2) (d := 1) fun t _ => ?_).mono
      (by rw [Finset.card_univ, Fintype.card_fin]; omega) le_rfl
    cases enc a t with
    | true => exact (HasACCircuit.var _).mono (by omega) (by omega)
    | false => simpa using (HasACCircuit.var (finProdFinEquiv (i, t))).not
  induction i using Fin.lastCases with
  | last =>
    simp only [decode_last]
    exact (HasACCircuit.const _).mono (by omega) (by omega)
  | cast i =>
    cases σ with
    | some a => exact (hsome i a).mono (by omega) (by omega)
    | none =>
      have key : ∀ z : Fin (m * s) → Bool, decode enc z i.castSucc = none ↔
          ∀ a ∈ Finset.univ, ¬ decode enc z i.castSucc = some a := by
        intro z
        simp [Option.eq_none_iff_forall_ne_some]
      rw [funext fun z => propext (key z)]
      refine (HasACCircuit.forall_mem fun a _ => (hsome i a).not).mono ?_ (by omega)
      rw [Finset.card_univ, show 2 * s + 1 + 1 = 2 * s + 2 from rfl]
      omega

private theorem encodeWord_eq_ofFn_iff (enc : α → Fin s → Bool) (w : List α)
    (z : Fin (w.length * s) → Bool) :
    encodeWord enc w = List.ofFn z ↔
      ∀ (i : Fin w.length) t, z (finProdFinEquiv (i, t)) = enc w[i] t := by
  let g : Fin w.length × Fin s → Bool := fun p => enc w[p.1] p.2
  have h : encodeWord enc w = List.ofFn fun j => g (finProdFinEquiv.symm j) := by
    rw [List.ofFn_mul, encodeWord, List.flatMap_def, ← List.ofFn_getElem_eq_map]
    congr 2
    funext i
    congr 1
    funext t
    change g (i, t) = _
    rw [← finProdFinEquiv.symm_apply_apply (i, t)]
    congr 2
    ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [h, List.ofFn_inj]
  constructor
  · rintro rfl i t
    exact congrArg g (finProdFinEquiv.symm_apply_apply (i, t))
  · intro H
    funext j
    rw [← finProdFinEquiv.apply_symm_apply j, H, Equiv.symm_apply_apply]

private theorem decode_eq_endMarked {enc : α → Fin s → Bool} (henc : Function.Injective enc)
    {w : List α} {z : Fin (w.length * s) → Bool} (h : encodeWord enc w = List.ofFn z) :
    decode enc z = endMarked w := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [decode_last, endMarked]
  | cast i =>
    rw [(decode_castSucc henc z i w[i]).mpr ((encodeWord_eq_ofFn_iff enc w z).mp h i)]
    simp [endMarked]

private theorem encodedLanguage_ofFn_iff {A : Type*} {K H : ℕ} {enc : α → Fin s → Bool}
    (henc : Function.Injective enc) (hs : 0 < s) (T : GeneralizedTransformer α A K H)
    (z : Fin (m * s) → Bool) :
    encodedLanguage enc T.language (List.ofFn z) = true ↔
      (∀ i ∈ (Finset.univ : Finset (Fin m)), ¬ decode enc z i.castSucc = none) ∧
        T.out (T.activations (decode enc z) K (Fin.last m)) = true := by
  simp only [encodedLanguage, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, h⟩
    have hlen : w.length = m := by
      have := congrArg List.length h
      rw [length_encodeWord, List.length_ofFn] at this
      exact Nat.eq_of_mul_eq_mul_right hs this
    subst hlen
    rw [decode_eq_endMarked henc h]
    exact ⟨fun i _ => by simp [endMarked], hw⟩
  · rintro ⟨h, hout⟩
    choose v hv using fun i => Option.ne_none_iff_exists'.mp (h i (Finset.mem_univ i))
    obtain ⟨w, hlen, hw⟩ : ∃ w : List α, ∃ hlen : w.length = m, ∀ i : Fin m,
        w[i.val]'(by omega) = v i := ⟨List.ofFn v, List.length_ofFn, fun i => by simp⟩
    subst hlen
    have henc' : encodeWord enc w = List.ofFn z :=
      (encodeWord_eq_ofFn_iff enc w z).mpr fun i => by
        rw [Fin.getElem_fin, hw i]
        exact (decode_castSucc henc z i _).mp (hv i)
    refine ⟨w, ?_, henc'⟩
    rw [decode_eq_endMarked henc henc'] at hout
    exact hout

end Decode

/-! ### Main results -/

/-- **Masked unique hard attention stays in non-uniform AC⁰.** Let $T$ be a generalized transformer
with $K$ layers and $H$ heads over an alphabet, whose pooling function is the unique hard
attention function under one mask (none, future or past), and let distinct symbols of the alphabet
have distinct encodings of length $s$; so the alphabet is finite. Then the decision problem of
being the encoding of a word that $T$ accepts lies in the non-uniform class $\mathsf{AC}^0$. The
input, attention, activation and output functions of $T$ are arbitrary.

This contains the generalized unique hard attention transformers of Hao, Angluin and Frank (no
mask) and their unique hard attention transformers; the proof is derived here. -/
theorem encodedLanguage_mem_AC0_of_pool_eq {α : Type*} {A : Type*} {K H s : ℕ}
    {enc : α → Fin s → Bool} (henc : Function.Injective enc) {T : GeneralizedTransformer α A K H}
    {μ : PoolMask} (hT : ∀ n i y a, T.pool n i y a = maskedUniqueHardPool μ n i y a) :
    encodedLanguage enc T.language ∈ AC0 := by
  classical
  have : Finite α := Finite.of_injective enc henc
  have : Fintype α := Fintype.ofFinite α
  set s₀ := Fintype.card α * (2 * s + 2) + (2 * s + 2) with hs₀
  obtain ⟨d, N, S, h⟩ := exists_layer_circuits hT s₀ 4 (le_refl K)
  let Q : Polynomial ℕ := 2 * (Polynomial.X * Polynomial.C (s₀ + 1) + 1 + (N * S + 1)) + 1
  have hQ : ∀ M, Q.eval M = 2 * (M * (s₀ + 1) + 1 + (N.eval M * S.eval M + 1)) + 1 := by
    intro M
    simp [Q]
  rw [mem_AC0_iff_hasACCircuit]
  refine ⟨d + 8, Q.comp (Polynomial.X + 1), fun n => ?_⟩
  have hQn : (Q.comp (Polynomial.X + 1)).eval n = Q.eval (n + 1) := by simp [Polynomial.eval_comp]
  rw [hQn]
  -- lengths on which the answer does not depend on the input
  have hconst : ∀ q : Prop, (∀ z : Fin n → Bool, encodedLanguage enc T.language (List.ofFn z) = true
      ↔ q) → HasACCircuit (Q.eval (n + 1)) (d + 8)
        fun z : Fin n → Bool => encodedLanguage enc T.language (List.ofFn z) = true := by
    intro q hq
    rw [funext fun z => propext (hq z)]
    exact (HasACCircuit.const q).mono (by rw [hQ]; omega) (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hconst (encodedLanguage enc T.language [] = true) fun z => by simp
  by_cases hdvd : s ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_comm s m] at hn ⊢
    have hs : 0 < s := Nat.pos_of_mul_pos_left hn
    obtain ⟨V, hVc, hV, hc⟩ := h (m * s) m (decode enc) fun i σ => hasACCircuit_decode henc i σ
    have hout : ∀ z : Fin (m * s) → Bool,
        T.out (T.activations (decode enc z) K (Fin.last m)) = true ↔
          ∃ v ∈ V.filter fun v => T.out v = true,
            T.activations (decode enc z) K (Fin.last m) = v := by
      intro z
      simp [hV z]
    rw [funext fun z => propext ((encodedLanguage_ofFn_iff henc hs T z).trans
      (and_congr_right fun _ => hout z))]
    refine HasACCircuit.mono (HasACCircuit.and (d := d + 7)
      (s := (m + 1) * (s₀ + 1) + 1 + (N.eval (m + 1) * S.eval (m + 1) + 1))
      ((HasACCircuit.forall_mem fun i _ => (hasACCircuit_decode henc i.castSucc none).not).mono
        ?_ (by omega))
      ((HasACCircuit.exists_mem fun v _ => hc (Fin.last m) v).mono ?_ (by omega))) ?_ le_rfl
    · rw [Finset.card_univ, Fintype.card_fin, ← hs₀, Nat.succ_mul]
      omega
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans hVc)) 1).trans (Nat.le_add_left _ _)
    · rw [← hQ, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      have := Nat.le_mul_of_pos_right m hs
      gcongr
  · refine hconst False fun z => ?_
    simp only [encodedLanguage, decide_eq_true_eq, iff_false, not_exists, not_and]
    intro w _ h
    apply hdvd
    have := congrArg List.length h
    rw [length_encodeWord, List.length_ofFn] at this
    exact ⟨w.length, by rw [← this, Nat.mul_comm]⟩

/-- **Unique-hard-attention transformers lie in non-uniform AC⁰** (Hao, Angluin and Frank,
Theorem 1). Fix numbers $K$ of layers and $H$ of heads, and an alphabet whose distinct symbols
have distinct encodings of length $s$; so the alphabet is finite.

* If $T$ is a generalized unique hard attention transformer (GUHAT) with $K$ layers and $H$ heads
  over this alphabet, then the decision problem of being the encoding of a word that $T$ accepts
  lies in the non-uniform class $\mathsf{AC}^0$: it is decided by a family of circuits, one for
  each input length, of constant depth and polynomial size with AND and OR gates of unbounded
  fan-in, unary NOT gates and constants. The input function $f(\sigma, i, n)$, and so the
  positional information, may depend arbitrarily on the position $i$ and the length $n$, and the
  attention, activation and output functions are arbitrary.
* The same holds if $T$ is a unique hard attention transformer (UHAT) with $K$ layers and $H$ heads
  over this alphabet, of any dimension $d$, with or without a future or past mask.

For $s \ge 1$ the decision problem holds of the encoding of a word exactly when $T$ accepts the
word (`encodedLanguage_encodeWord`); the empty word is included.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), 800–810, Theorem 1 (not read;
unverified). The statement for every fixed-length encoding of the symbols and for the masked
versions, and the proof, are derived here. -/
theorem uniqueHardAttention_encodedLanguage_mem_AC0 {α : Type*} {K H s : ℕ}
    {enc : α → Fin s → Bool} (henc : Function.Injective enc) :
    (∀ (A : Type u) (T : GeneralizedTransformer α A K H), T.IsGUHAT →
      encodedLanguage enc T.language ∈ AC0) ∧
    ∀ (d : ℕ) (T : GeneralizedTransformer α (Fin d → ℚ) K H), T.IsUHAT →
      encodedLanguage enc T.language ∈ AC0 :=
  ⟨fun _ _ hT => encodedLanguage_mem_AC0_of_pool_eq (μ := .none) henc hT,
    fun _ _ ⟨_, _, hT⟩ => encodedLanguage_mem_AC0_of_pool_eq henc hT⟩

end Cslib.MachineLearning.TransformerRecognizer
