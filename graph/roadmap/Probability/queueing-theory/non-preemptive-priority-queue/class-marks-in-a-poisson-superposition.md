# Class marks in a Poisson superposition

Let $r\ge 1$ independent homogeneous Poisson processes on nonnegative time have rates $\lambda_j\ge 0$, with $\lambda=\sum_{j=1}^r\lambda_j>0$. Superpose their arrival streams and label each arrival by the stream it came from. Almost surely there are no simultaneous arrivals. The sequence of class labels in increasing arrival order is independent of the pooled arrival times and consists of independent, identically distributed labels with probabilities $P(J=j)=\lambda_j/\lambda$. A zero-rate stream never supplies a label.

Equivalently, the joint law of the original streams is obtained by independently marking each arrival of a rate-$\lambda$ Poisson process with these label probabilities, and retaining the arrivals of each label in its own stream.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the independent component processes.

## Proof depends on

- [Superposition](../../point-processes/poisson-processes/add.md): the total rate of the pooled stream.
- [Thinning](../../point-processes/poisson-processes/thinning-2.md): the marginal law of a stream selected by independent class labels.

## Sources

- G. Last and M. Penrose, [*Lectures on the Poisson Process*](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), Cambridge University Press, 2017, authors' version of 21 August 2017. Theorems 3.3 and 5.1 give superposition and mapping of the class streams on time–label space; Proposition 6.16 gives the converse to marking for their diffuse time intensity. Definition 5.3 and Theorems 5.8 and 7.6 identify the class streams and the independent sequence of labels and arrival gaps; Proposition 6.9 gives simplicity of the time projection.
- R. G. Gallager, [*Discrete Stochastic Processes*](https://eng.libretexts.org/Bookshelves/Electrical_Engineering/Signal_Processing_and_Modeling/Discrete_Stochastic_Processes_(Gallager)/02:_Poisson_Processes/2.03:_Combining_and_Splitting_Poisson_Processes), §2.3, LibreTexts page 44607, last modified 22 May 2022, preceding Figure 2.6 and the concluding paragraph of the splitting argument (the two-stream case).
