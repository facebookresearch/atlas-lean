# Not every Riemannian metric admits a dually flat structure

The answer to [Amari's question about existence](every-metric-admits-dually-flat-structur.md) is negative. For some $n \in \mathbb{N}$, there are an open set $U \subseteq \mathbb{R}^n$ and a real $n \times n$ matrix field $g$ on $\mathbb{R}^n$ with smooth entries on $U$ and positive definite at every point of $U$, for which no array $T = (T_{ijk})$ of real functions on $\mathbb{R}^n$ satisfies all three conditions:

- Each $T_{ijk}$ is smooth on $U$.
- At every point of $\mathbb{R}^n$, $T_{ijk} = T_{jik} = T_{ikj}$ for all indices.
- For both signs, the connection with coefficients $\Gamma^k_{ij} \pm \tfrac12 \sum_l g^{kl} T_{ijl}$ has zero curvature throughout $U$.

Here $\Gamma^k_{ij}$ are the Levi-Civita symbols of $g$ and $g^{kl}$ are the entries of $g^{-1}$.

## Sources

- Problem provenance: [UnsolvedMath Contributors, *UnsolvedMath: A Curated Collection of Open Mathematics Problems* (ulamai/UnsolvedMath v1.8.0, CC BY 4.0, record UM-06000003, AMR-059-0003) (not read; unverified)](<https://huggingface.co/datasets/ulamai/UnsolvedMath>). Original attribution for this record: S. Amari in H. Furuhata, H. Matsuzoe and H. Urakawa, *Open problems in affine differential geometry and related topics*, Interdiscip. Inform. Sci. 4 (1998), no. 2 (item 1(c)) (not read; unverified).
- [S. Amari and J. Armstrong, *Curvature of Hessian manifolds*, Differential Geom. Appl. 33 (2014), 1–12 (§1 Problem 1 and §2 Theorem 1) (not read; unverified)](<https://arxiv.org/abs/1312.1103>).
