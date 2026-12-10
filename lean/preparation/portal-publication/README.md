# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zelinsky’s Conjecture 1 on prime-factor inequalities in Euler-form integers

## Original statement

    Let $E$ be the set of positive integers $n=p^a m^2$ with $p$ prime, $a,m$ positive integers, $p\equiv a\equiv 1\pmod 4$, and $\gcd(p,m)=1$. Let $\omega(n)$ count the distinct prime factors of $n$, and let $\Omega(n)$ count the prime factors with multiplicity. For real $\alpha,\beta$, define
    $$
    E_{\alpha,\beta}=\{n\in E:\Omega(n)\ge \alpha\omega(n)+\beta\},
    \qquad
    E_{\alpha,\beta}(x)=\#\{n\in E_{\alpha,\beta}:n\le x\}.
    $$
    
    Zelinsky’s Conjecture 1 asserts that for all real $\alpha_1,\alpha_2,\beta_1,\beta_2$ with $\alpha_1>\alpha_2>2$, both
    $$
    E_{\alpha_1,\beta_1}\subseteq E_{\alpha_2,\beta_2}
    \qquad\text{and}\qquad
    \lim_{x\to+\infty}\frac{E_{\alpha_1,\beta_1}(x)}{E_{\alpha_2,\beta_2}(x)}=0
    $$
    hold.

## Source or original work

    Joshua Zelinsky, On the Total Number of Prime Factors of an Odd Perfect Number, Integers 21 (2021), Article A76, published 3 August 2021. §7, pp. 47–48 (PDF pp. 47–48). Page 47 defines E and its counting convention. Page 48 defines OR and “substantially stronger” and states Conjecture 1.

## Definitions and assumptions

    The square factor $m^2$ can be even or odd. All four real parameters are fixed in the limit. Since $E_{\alpha,\beta}(x)=E_{\alpha,\beta}(\lfloor x\rfloor)$ for $x\ge 1$, the Lean target takes the limit over natural thresholds.
