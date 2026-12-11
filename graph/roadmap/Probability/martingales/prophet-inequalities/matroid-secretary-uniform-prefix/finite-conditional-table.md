# Reconstruction from a table of finite conditional laws

Let $A,B$ be finite sets with their discrete measurable structures, let $R$ have probability law $\mu$ on $A$, and let $o:A\to B$. Fix $a_0\in A$. For each $b\in B$ let $T_b$ have law $\mu$ conditioned on $o^{-1}(\{b\})$ when this set has positive mass, and law $\delta_{a_0}$ otherwise. Draw the table $T=(T_b)_{b\in B}$ with independent coordinates. Independently of the table, draw $B_0$ with the law of $o(R)$. Then

$$
(B_0,T_{B_0})\ \stackrel{d}{=}\ (o(R),R).
$$

The identity determines the law of the whole reconstructed value, not just the observation. The choice of fallback at a zero-mass observation does not change this joint law.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [`OAI.MatroidProphet.Secretary.conditionalSourceLaw`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/Coupling.lean#L81-L92) and [`conditional_table_joint`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/Coupling.lean#L119-L154) (the joint law), at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`; [MatroidSecretary kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json), 10 October 2026.
