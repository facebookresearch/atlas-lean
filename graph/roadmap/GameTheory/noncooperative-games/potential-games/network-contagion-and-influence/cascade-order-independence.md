# Order independence of cascade trials

Let $G$ be a directed graph on a vertex set $V$ with decidable equality, and let $p$
be a cascade model. For a target $v$ and a list $\mathbf u=(u_1,\ldots,u_r)$ of distinct
in-neighbours of $v$, set

$$q_v(\mathbf u)=\prod_{i=1}^{r}\bigl(1-p(u_i,v,\{u_1,\ldots,u_{i-1}\})\bigr).$$

Here the prior failure set before the first trial is empty, and the product for
an empty list is one. The model is order independent on $G$ in this sense if
$q_v(\mathbf u)=q_v(\mathbf w)$ for every $v$, every such list $\mathbf u$, and every
permutation $\mathbf w$ of that list. This condition compares orders starting from
empty prior history; it does not quantify over additional prior failures.

## Related topics

- [Cascade activation probabilities](cascade-activation-probabilities.md)
- [Independent cascade model](independent-cascade-model.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §1.1, the $S=\emptyset$ specialization of the product condition, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
