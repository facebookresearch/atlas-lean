# Every field is in the flat case or in the contracting case

Let $K$ be a field. Following the source, $K$ is in the *flat case* if all finite subsets of all Euclidean spaces, with their metrics, are prices over $K$, and in the *contracting case* if there are an integer $\mu\ge2$ and a real $t$ with $1\le t$ and $t^2<\mu$ such that $D_w(\mu)\le t\,D_w(1)$ for every price $w$ over $K$ on $\mathrm{Mat}_\mu(\mathbb F_2)$ (the $\mu\times\mu$ matrices over $\mathbb F_2$), where $D_w(r)^2$ is the mean of $w(a,a+W)^2$ over all matrices $a$ and all matrices $W$ of rank $r$.

**Theorem.** For every field $K$, one of the two cases occurs: $K$ is in the flat case or in the contracting case.

## Depends on

None.

## Expansion

The page is not ready because the notion of a price over $K$ is not stated on any page (see the page on the flat case), and the proof is not stated on any page. In the Lean development the proof is by contradiction: if $K$ is not contracting, it constructs an extremal price on $\mathrm{Mat}_\mu(\mathbb F_2)$ and shows from the properties of ranks that every finite subset of a Euclidean space is a price (`thm_alt_extremal` to `thm_alt_euclidean`, `Paper/Alternative.lean`, about 900 lines). Each step needs its own page before the theorem can be marked ready.

## Sources

- Anthropic, [Paper: Theorem thm:alt, as `thm_alt`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L920-L925): "One of the two cases occurs." The cases are [Paper: Definition def:cases](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Alternative.lean#L48-L59).
