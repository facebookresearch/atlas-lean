# The total search class TFΣ₂P

A bitstring relation $R$ belongs to
$\mathrm{TF}\Sigma_2\mathrm{P}$ under the polynomial balance convention if:

* Each input $x$ has at least one answer $y$ with $R(x,y)$.
* There is one polynomial $p$ with natural coefficients such that every answer $y$ to every
  input $x$ satisfies $|y|\le p(|x|)$, including when $x$ is empty.
* The language of canonically encoded pairs $(x,y)$ satisfying $R(x,y)$ belongs to
  $\mathrm{coNP}$. Malformed encodings are rejected.

## Sources

- [O. Korten, *The Hardest Explicit Construction* (arXiv:2106.00875v3, §2, Definition 1, p. 7)](<https://arxiv.org/abs/2106.00875v3>) for the related short-witness formulation. The convention here bounds every answer, not just one per input.
