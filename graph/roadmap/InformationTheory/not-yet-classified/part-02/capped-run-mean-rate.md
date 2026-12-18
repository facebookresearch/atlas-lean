# Mean bit rate of tagged, capped run-length coding

For iid bits with
one-probability $0\lt p<1$, split each constant run into chunks of at most 255
bits and spend nine bits per chunk. The expected output length divided by
the input length tends to nine times the sum, for $a=p,1-p$, of
$a(1-a)/(1-a^{255})$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part II, Exercise II.6, p. 266, asks for the limiting bit rate using nine-bit tagged chunks of lengths up to 255 at one-probability $1/128$. The formula for all interior biases and the treatment of the final partial chunk are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
