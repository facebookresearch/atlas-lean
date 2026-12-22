# Triangle inequality and pseudometric property of Le Cam distance

One-sided Le Cam deficiency satisfies the triangle inequality $\delta(\mathcal{E}, \mathcal{G}) \le \delta(\mathcal{E}, \mathcal{F}) + \delta(\mathcal{F}, \mathcal{G})$ with $0 \le \delta(\mathcal{E}, \mathcal{F}) \le 2$ and $\delta(\mathcal{E}, \mathcal{E}) = 0$, so $\Delta$ is a pseudometric on experiments with fixed $\Theta$ and a metric on experiment types $\mathbf{E}(\Theta)$.

Let $\Theta$ be a nonempty parameter set and let $\mathcal{E}, \mathcal{F}, \mathcal{G}$ be statistical experiments indexed by $\Theta$. Then:

1. $0 \le \delta(\mathcal{E}, \mathcal{F}) \le 2$ and $\delta(\mathcal{E}, \mathcal{E}) = 0$.
2. $\delta(\mathcal{E}, \mathcal{G}) \le \delta(\mathcal{E}, \mathcal{F}) + \delta(\mathcal{F}, \mathcal{G})$.
3. $\Delta(\mathcal{E}, \mathcal{E}) = 0$, $\Delta(\mathcal{E}, \mathcal{F}) = \Delta(\mathcal{F}, \mathcal{E})$, and $\Delta(\mathcal{E}, \mathcal{G}) \le \Delta(\mathcal{E}, \mathcal{F}) + \Delta(\mathcal{F}, \mathcal{G})$.

Consequently, $\Delta$ induces a metric on the quotient $\mathbf{E}(\Theta)$ of experiment types (identifying experiments with $\Delta(\mathcal{E}, \mathcal{F}) = 0$).

## Proof sketch

The bounds $0 \le \delta \le 2$ hold because every pair of probability measures satisfies $0 \le \|\mu - \nu\|_1 \le 2$, and the identity transition $I : L(\mathcal{E}) \to L(\mathcal{E})$ witnesses $\delta(\mathcal{E}, \mathcal{E}) = 0$. For subadditivity, fix $\eta > 0$ and choose transitions $T_1 : L(\mathcal{E}) \to L(\mathcal{F})$ and $T_2 : L(\mathcal{F}) \to L(\mathcal{G})$ with $\sup_\theta \|T_1 P_\theta - Q_\theta\|_1 \le \delta(\mathcal{E}, \mathcal{F}) + \eta$ and $\sup_\theta \|T_2 Q_\theta - R_\theta\|_1 \le \delta(\mathcal{F}, \mathcal{G}) + \eta$. The composition $T_2 \circ T_1 : L(\mathcal{E}) \to L(\mathcal{G})$ is a transition, and because transitions contract the total-variation norm ($\|T_2 \nu\|_1 \le \|\nu\|_1$), the triangle inequality gives

$$
\|T_2(T_1 P_\theta) - R_\theta\|_1 \le \|T_2(T_1 P_\theta - Q_\theta)\|_1 + \|T_2 Q_\theta - R_\theta\|_1 \le \|T_1 P_\theta - Q_\theta\|_1 + \|T_2 Q_\theta - R_\theta\|_1
$$

for every $\theta \in \Theta$. Taking $\sup_\theta$ and letting $\eta \downarrow 0$ proves (2), and taking the maximum of the two directions yields (3).

## Depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](le-cam-pseudometric.md)
- [Data-processing inequality for total variation](../../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)

## Proof depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](le-cam-pseudometric.md)
- [Data-processing inequality for total variation](../../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/total-variation-dist-comp-le-self.md)
- [Triangle inequality for total variation distance](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-triangle.md)

## Sources

- L. Le Cam, "Sufficiency and approximate sufficiency", *Annals of Mathematical Statistics* 35(4) (1964), 1419–1455, Proposition 1, [DOI:10.1214/aoms/1177700372](https://doi.org/10.1214/aoms/1177700372).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Section 59, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
