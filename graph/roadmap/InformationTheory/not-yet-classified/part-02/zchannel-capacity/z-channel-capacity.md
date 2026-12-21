# Capacity and maximizing input of the Z channel

For $0 ≤ f < 1$, put
$a=h(f)/(1-f)$, where $h$ is binary entropy in nats. The supremum of mutual information over
all input laws is
$C=\log_2(1+e^{-a})$ bits. It is attained, and a law attains it exactly when its mass
on input $1$ is $1/((1-f)(1+e^a))$.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §19.3, pp. 380–381, gives the optimizing input bias and evaluates capacity by inserting it into the binary-entropy expression. The closed bit-capacity formula and the characterization of all maximizers for $0\le f<1$ are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here are this formalization’s own.
