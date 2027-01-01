# Uniform angular success at a finite sample budget

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

For $d\ge3$, let an admissible seeded learner retain $M$ bits and have horizon $T\ge0$. Write $P_{\rm av}(\varepsilon)$ for its angular success under the uniform sphere prior, including its independent seed and Gaussian rows. For every $\varepsilon>0$ and natural $a,q$ with $q\ge2$, $2q\le a$ and $2a\le d-1$,

$$
P_{\rm av}(\varepsilon)\le (T+1)\,3\cdot4^d\varepsilon^a
\left(32768^d\,2^{M/q}\right)^{\lfloor T/q\rfloor+1}.
$$

The exponent $M/q$ in the state factor is a real quotient. In contrast, the number of factors uses integer division and is **not** $\lceil T/q\rceil$.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Uniform Success](uniform-success-2.md)

## Proof depends on

- [A stopped output is witnessed by a fixed-budget prefix](stopped-output-prefix-witness.md)
- [Local spherical mass of a terminal accuracy cap](terminal-accuracy-cap-mass.md)
- [Backward propagation of local mass through a finite-state stream](backward-block-mass-budget.md)

## Sources

- [Claimed proof of the prefix laws and the bound for a measurable route](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Transfer.lean#L27-L81).
- [Claimed proof of the fixed-seed estimate and `streaming_success_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Success.lean#L23-L100); [claimed proof of the finite real factor at success two thirds](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Precision.lean#L22-L43).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
