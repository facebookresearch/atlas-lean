# Maximum-likelihood syndrome decoding for additive noise

For any linear code given by
its parity-check matrix over a finite field and any distribution of the additive noise, there
is a table choosing a most probable error for each attainable syndrome. Subtracting that
error gives a maximum-likelihood codeword. Each decoding region is the translate of the
zero region by its codeword; in particular every codeword has the same error probability,
so maximum error equals average error, even if likelihoods tie.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16 August 2024, §18.6, Definition 18.11 and Theorem 18.12, pp. 362–363, for uniform messages. The statement for an arbitrary prior is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
