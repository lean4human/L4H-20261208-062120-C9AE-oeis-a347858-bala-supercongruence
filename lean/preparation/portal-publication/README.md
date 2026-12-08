# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Peter Bala’s supercongruence conjecture for OEIS A347858

## Original statement

    For each nonnegative integer $m$, define the factorial ratio of OEIS A347858 by
    
    $$
    a(m)=\frac{(9m)!}{(3m)!\,(2m)!}\,
          \frac{\Gamma(1+m/2)}{\Gamma(1+9m/2)}.
    $$
    
    Here $\Gamma$ is the Gamma function, so the fractional factorial convention is $x!=\Gamma(1+x)$. Bala conjectured that for every prime $p\ge 5$ and all positive integers $n,k$,
    
    $$
    a(np^k)\equiv a(np^{k-1})\pmod{p^{3k}}.
    $$
    
    The congruence means that both terms are integers and their difference is an integer multiple of $p^{3k}$.

## Source or original work

    Peter Bala added the conjecture to OEIS A347858 in revision #2 on September 19, 2021. The internal entry in revision #16 records it in the %F field under “Conjectural congruences”.

## Definitions and assumptions

    $p$ is a prime with $p\ge 5$, and $n,k$ are positive integers. The ratio is defined at every $m\ge 0$ using positive real Gamma arguments. Every positive $n$ is allowed, including multiples of $p$.
