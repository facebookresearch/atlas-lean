# Sensitivity of three-dimensional cellular automata is $\Sigma^0_3$-hard

Under fixed computable codings, let $\mathcal S_{ens}^{(3)}$ be the set of three-dimensional cellular automata that are sensitive to initial conditions. There is a computable map $i\mapsto I_i$ from Turing-machine indices to [three-dimensional stacked-simulation automata](three-dimensional-stacked-simulation-cellular-automaton.md) such that

$$
I_i\in\mathcal S_{ens}^{(3)}
\quad\Longleftrightarrow\quad
M_i\text{ halts on all but finitely many finite inputs}.
$$

Therefore the [cofiniteness index set](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md) many-one reduces to $\mathcal S_{ens}^{(3)}$, so sensitivity of three-dimensional cellular automata is $\Sigma^0_3$-hard.

## Proof sketch

If $M_i$ has infinitely many nonhalting inputs, choose such inputs of strictly increasing lengths and place their valid simulations on successive horizontal planes in the two halves prescribed by $I_i$. The resulting purely solid configuration is an equicontinuous point, so $I_i$ is not sensitive. Conversely, every equicontinuous point of $I_i$ restricts on each horizontal plane to an equicontinuous point of $G_{\langle i\rangle}$: the extra three-dimensional rules never change a liquid cell and only erase solid cells. Each plane therefore simulates a finite nonhalting input, while the [stacking lemma](stacked-simulations-have-strictly-increasing-input-lengths.md) forces infinitely many different input lengths. Thus an equicontinuous point exists exactly when $M_i$ has infinitely many nonhalting inputs; when it has only finitely many, the erosion-and-infiltration mechanism makes $I_i$ sensitive.

## Remarks

The first sentence of the proof of Proposition 12 says that $I_i$ is sensitive if and only if $M_i$ has infinitely many nonhalting inputs. The construction paragraph before $G_{\langle i\rangle}$ instead states sensitivity if and only if $M_i\in\mathrm{COFIN}$, and the two directions that follow Proposition 12 characterize *equicontinuous points* by infinitely many nonhalting inputs. This page follows those mutually consistent passages and the proposition's stated reduction from $\mathrm{COFIN}$.

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [The cofiniteness index set is $\Sigma^0_3$-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md)
- [Equicontinuity of the finite-input simulation automaton](equicontinuity-of-finite-input-simulation-automaton.md)
- [Stacked simulations have strictly increasing input lengths](stacked-simulations-have-strictly-increasing-input-lengths.md)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: the construction paragraph before $G_{\langle i\rangle}$, Proposition 12 and its proof.
