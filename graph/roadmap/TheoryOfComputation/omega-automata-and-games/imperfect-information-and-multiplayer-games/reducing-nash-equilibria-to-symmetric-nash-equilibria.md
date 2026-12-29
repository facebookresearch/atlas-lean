# Reducing Nash equilibrium existence to symmetric Nash equilibrium existence

Let $\mathcal G$ be an $n$-player [symmetric game network](symmetric-game-networks-with-partial-observation.md) on a one-player arena $G$, with a symmetric representation $\pi$. From $\mathcal G$ one can build in polynomial time an $n$-player symmetric game network $\mathcal H$, of which $\pi$ is again a symmetric representation, such that for every configuration $t=(s_0,\dots,s_{n-1})$ of $\mathcal G$: $\mathcal G$ has a Nash equilibrium from $t$ exactly when $\mathcal H$ has a Nash equilibrium from $(H^0(s_0),\dots,H^{n-1}(s_{n-1}))$ that is symmetric for $\pi$.

Here the one-player arena of $\mathcal H$ consists of $n$ disconnected copies of $G$, and $H^j(s)$ is the copy of the state $s$ in the $j$-th of them. Player $i$ of $\mathcal H$ cannot tell two configurations apart when the configurations of $\mathcal G$ they copy are $\equiv_i$-equivalent and player $i$ is in the same copy in both; so it observes what it observes in $\mathcal G$ and, in addition, its own copy. As the copies are disconnected, each player stays in one copy along a play, and a play of $\mathcal H$ belongs to the objective of player $i$ exactly when the play of $\mathcal G$ it copies belongs to $\Omega_i$. The number of players is unchanged and the objectives are those of $\mathcal G$ carried over to the copies, so the payoffs correspond.

## Depends on

- [Symmetric game networks with partial observation](symmetric-game-networks-with-partial-observation.md)

## Proof depends on

None.

## Sources

- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph games with partial observation", *Information and Computation* 254, pp. 238–258, 2017, doi:[10.1016/j.ic.2016.10.010](https://doi.org/10.1016/j.ic.2016.10.010) (not read; unverified), the journal version of the same work; read in the authors' copy on their laboratory's publication server, <http://www.lsv.fr/Publis/PAPERS/PDF/BMV-ic16.pdf> (the version its footer dates July 6, 2016, as submitted to the journal), whose numbering is used here: Section 3.1, Proposition 18 and its proof, pp. 16–21: the construction of $\mathcal H$ and its initial configuration, Lemma 20 (the representation $\pi$ of $\mathcal G$ represents $\mathcal H$) and Lemmas 21 and 22 (the two directions, from a configuration and its copy).
- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games with partial observation", in *Proceedings of the 2nd International Workshop on Strategic Reasoning (SR 2014)*, Electronic Proceedings in Theoretical Computer Science 146, pp. 49–55, 2014, doi:[10.4204/EPTCS.146.7](https://doi.org/10.4204/EPTCS.146.7); read in arXiv:1404.0839v1 ([arXiv](https://arxiv.org/abs/1404.0839v1)), the published version, whose numbering is used: Proposition 10 and the paragraph before it (Section 2.1), the same statement.
