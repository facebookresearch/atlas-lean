# Correctness of the reduction

For every bit string $x$, 3-COLOR accepts $x$ exactly when
BINARY CONSTRAINT SATISFACTION accepts the image of $x$ under the reduction map. This is the
correctness component of `Cslib.Complexity.PolyManyOneRed col3Dec binaryCspDec`.
