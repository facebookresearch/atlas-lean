# Either flows or heads determine a water state with a reference head

Consider a finite pipe network connected after ignoring arc directions. Fix all nodal net inflows, a reference node and its head. Each passive pipe has the signed quadratic drop $cq|q|$ with $c>0$, where $q$ is the signed flow. Each stopped pump uses a lossy bypass of this type. Running pumps have fixed speeds and the decreasing quadratic gain on their admissible intervals.

Suppose $(q,H)$ and $(q',H')$ satisfy the steady water equations with these same data and device settings. Here $q,q'$ are the vectors of arc flows and $H,H'$ those of nodal heads. Then

$$
q=q'\quad\Longleftrightarrow\quad H=H'.
$$

## Depends on

- [Steady water flow with prescribed pump settings and reservoir data](supplied-head-equations.md)

## Proof depends on

- [Flow order agrees with head-drop order on an admissible arc](pipe-and-pump-drop-order.md)

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §III, Definition 1, the observation preceding Lemma 1 and Lemma 1, p. 3.
