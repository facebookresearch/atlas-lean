# Positional scoring rule

A positional scoring rule awards a fixed number of points to each rank position on every ballot and elects the alternatives with the largest point total; plurality, Borda and antiplurality are the basic examples.

**Setting.** Let $A$ be a finite set with $m=|A|\ge 2$ and $\mathcal{L}(A)$ the set of strict linear orders on $A$. An anonymous profile is a vector $\mathbf{n}=(n_\sigma)_{\sigma\in\mathcal{L}(A)}\in\mathbb{Z}_{\ge 0}^{\mathcal{L}(A)}$ with $\sum_\sigma n_\sigma\ge 1$; $n_\sigma$ voters report $\sigma$. For $\sigma\in\mathcal{L}(A)$ and $a\in A$, $\mathrm{pos}_\sigma(a)\in\{1,\dots,m\}$ is the rank of $a$, with $1$ the top.

**Definition (positional scoring rule).** A score vector is $s=(s_1,\dots,s_m)\in\mathbb{R}^m$ with $s_1\ge s_2\ge\dots\ge s_m$ and $s_1>s_m$. The score of $a$ at $\mathbf{n}$ and the chosen set are

$$
S_s(a;\mathbf{n})=\sum_{\sigma\in\mathcal{L}(A)} n_\sigma\, s_{\mathrm{pos}_\sigma(a)},\qquad f_s(\mathbf{n})=\arg\max_{a\in A} S_s(a;\mathbf{n}).
$$

For integer scores this is the [positional scoring rule](../../computational-social-choice/distortion-of-cardinal-utilities/positional-scoring-rule.md) of the page on voting rules for finite electorates; real score vectors and the composite rules below extend it.

**Composite rules.** For a finite sequence of real vectors $s^1,\dots,s^k$ (not necessarily monotone), the composite rule sets $F_1=\arg\max_{a\in A}S_{s^1}(a;\mathbf{n})$ and $F_j=\arg\max_{a\in F_{j-1}}S_{s^j}(a;\mathbf{n})$, and outputs $F_k$.

**Conventions.** $f_s(\mathbf{n})$ is nonempty because $A$ is finite. Replacing $s$ by $\alpha s+\beta(1,\dots,1)$ with $\alpha>0$ leaves $f_s$ unchanged. Plurality is $(1,0,\dots,0)$, Borda is $(m-1,m-2,\dots,0)$, antiplurality is $(1,\dots,1,0)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Young, H. P. (1975). [Social Choice Scoring Functions](https://doi.org/10.1137/0128067). SIAM Journal on Applied Mathematics 28, 824-838.
