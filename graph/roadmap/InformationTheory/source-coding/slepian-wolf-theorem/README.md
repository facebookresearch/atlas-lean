# Slepian–Wolf theorem

Two correlated sources on finite alphabets emit independent and identically distributed pairs
$(X_i, Y_i)$. Each source is compressed by its own encoder, and one decoder recovers both blocks. The
Slepian–Wolf theorem describes the rate pairs at which this works with vanishing error probability:
every pair with $R_1 > H(X \mid Y)$, $R_2 > H(Y \mid X)$ and $R_1 + R_2 > H(X, Y)$ is achievable, and
every achievable pair satisfies the same three inequalities with $\ge$.

- [Distributed lossless source codes and achievable rate pairs](distributed-lossless-source-codes.md)
- [Converse of the Slepian–Wolf theorem](slepian-wolf-converse.md)
- [Achievability in the Slepian–Wolf theorem](slepian-wolf-achievability.md)

## Related topics

- [Joint typicality (finite iid)](../joint-typicality.md)
- [Slepian-Wolf core: chain rule and random binning](../slepian-wolf-core-chain-rule-and-random-binning/README.md)

## Sources

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010),
  Lecture Notes 11, pp. 11-2 to 11-19. <https://arxiv.org/pdf/1001.3404v4> The arXiv listing (v5) states that the
  notes were converted into the book A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge
  University Press, 2011 (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025,
  Section 11.6 and Theorem 11.16, pp. 224–226; author's copy (prepublication edition of 16 August 2024):
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
