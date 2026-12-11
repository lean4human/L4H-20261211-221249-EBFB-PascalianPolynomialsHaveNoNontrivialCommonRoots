# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Levens’s conjecture on common roots of Pascalian polynomials

## Original statement

    For each nonnegative integer $r$, define the Pascalian polynomial by
    
    $$
    P_r(z)=\sum_{j=0}^{r}\binom{r}{\left\lfloor(r-j)/2\right\rfloor}z^{r-j}.
    $$
    
    Prove or disprove the following conjecture. For all $n,k\in\mathbb{N}$ with $1\le k\le n$ and all $z\in\mathbb{C}$, the implication below holds.
    
    $$
    \bigl(P_n(z)=0 \land P_{n-k}(z)=0\bigr)\Longrightarrow z=-1.
    $$

## Source or original work

    Owen Levens, Polynomials Arising from Sorted Binomial Coefficients, 2025. Section Four, subsection One, Conjecture Four dot Four, page thirteen. Section Seven, first question, page twenty.

## Definitions and assumptions

    The trivial root is $-1$, which occurs exactly at odd indices. The definition includes $P_0(z)=1$.
