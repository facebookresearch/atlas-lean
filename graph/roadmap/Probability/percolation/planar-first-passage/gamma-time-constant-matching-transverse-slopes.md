# Matching transverse slopes of the planar Gamma time constant

Assign independent, identically distributed Gamma passage times of shape $a>0$ and rate $r>0$ to the unoriented nearest-neighbor edges of $\mathbb Z^2$. Let $\mu$ be the deterministic norm from the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md). For each $s\in[-1,1]$, put $\phi_s(u)=\mu(1,s+u)$. Then the left and right derivatives of $\phi_s$ at $0$ agree. Equivalently, the two limits of $(\phi_s(u)-\phi_s(0))/u$ as $u$ tends to $0$ through negative and positive values are equal. These limits exist and are finite because a norm restricted to this affine line is convex and Lipschitz.

## Depends on

- [Gamma environment](gamma-environment.md).
- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md).
- [Passage time](passage-time.md).

## Proof

The named proof uses the Gamma mean norm, the continuous, homogeneous extension of the normalized lattice expectation limits. The same source proves that this norm gives the almost-sure directional limit. Any deterministic norm giving that limit is the same: at each fixed direction the two limiting values agree on the intersection of the two probability-one events for that direction.

The two one-sided slopes are ordered by convexity. If they were separated, the proof chooses a positive defect scale from their gap. The spatial-path estimate bounds the total excess cost of a long simple path, relative to the linear support with slope halfway between them, below by a positive constant times the number of full spatial blocks. A near-optimal simple path to $(n,\lfloor sn\rfloor)$ has a number of full blocks growing at least linearly in $n$. The endpoint rounding contributes only a bounded error to the affine support. The resulting linear excess contradicts the directional passage-time limit. The argument uses paths within a fixed additive error of the infimum; it does not assume that geodesics exist.

## Expansion

Separate the scale choice from the gap in the slopes (`gamma_witness_scale`), the eventual excess-cost estimate for paths decomposed into full spatial blocks (`ae_eventually_spatial_long_paths`), and its contradiction with the rounded directional limit (`long_paths_contradict_directional_limit`). Keep the bound $|s|\le 1$ and the fixed-direction probability-one assertion until the analytic extension is applied.

## Sources

- OpenAI, [`CrossingBridge.gamma_no_corner`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/ActualNoCorner.lean#L14-L49), [`long_paths_contradict_directional_limit`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/NoCornerContradiction.lean#L11-L74), and [`GammaEnvironment.isTimeConstant`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/ActualTimeConstant.lean#L13-L19). These steps enter the [checked `gamma_differentiability` theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L20-L27); see the [GammaPassage certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L6591-L6626) (October 10, 2026).
