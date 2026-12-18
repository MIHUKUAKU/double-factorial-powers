"""Reproduce the integer and rational checks in prime-cube-18.md.
Python 3.9+, standard library only. Run with assertions enabled.
The separate C++ file handles the finite square search.
"""
import math
from fractions import Fraction as Q


def primes_up_to(m):
    ok = bytearray(b"\1") * (m + 1)
    ok[:2] = b"\0\0"
    for p in range(2, math.isqrt(m) + 1):
        if ok[p]:
            ok[p*p::p] = bytes((m-p*p)//p + 1)
    return [p for p in range(2, m+1) if ok[p]]


PRIMES = primes_up_to(20000)


def floor_root(x, k):
    lo, hi = 0, 1 << ((x.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= x:
            lo = mid
        else:
            hi = mid
    return lo


def root_lower(z, k):
    d = 10**12
    return Q(floor_root((z.numerator*d**k)//z.denominator, k), d)


def weights():
    # Independent rational verification of the rows E,V of Hotta, Lemma 4.1.
    E = [Q(i,1000) for i in (736,472,400,328,270,230,199,173,154,138)]
    V = [Q(i,1000) for i in (829,657,536,415,323,266,226,197,174,157)]
    q = Q(13,4)
    r = [q*root_lower(t,4) for t in (Q(3,4),Q(1,12))]
    lam = [(root_lower(t,2)-1)/(q-1) for t in r]
    eta, rho = Q(328488,10**6), Q(9949,10**5)
    assert lam[0] > eta and lam[1] > rho
    assert sum(lam)/2 > Q(23567,100000)
    for m in range(1,11):
        if m <= 2:
            g = [Q(m-2,2)]*2
        else:
            d = Q(m,2)-1
            g = []
            for t in r:
                c = min(Q(m,2), (1+t)*d/2)
                g.append(2*(root_lower(t*d*(2*c-d),2)-c)/(q-1))
        assert sum(g)/2 >= Q(23567,100000)*m-E[m-1]
        assert g[0] >= eta*m-V[m-1]
        if m >= 5:
            assert g[1] >= rho*m
    coeff = E[0]*Q(101624,100000)-Q(98,100)*sum(
        (E[j-2]-E[j-1])/(2*j-1) for j in range(2,11))
    assert coeff < Q(622,1000)
    assert Q(69,1000)*Q(181,10)>2*Q(622,1000)+Q(21,10**8)
    assert Q(69,1000)*11 > E[0]*Q(101624,100000)+Q(21,10**5)
    assert Q(946,10000)*Q(181,10)>2*V[0]*Q(101624,100000)+Q(20,10**8)
    print("E,V score and slope checks passed. Odd coefficient", coeff, float(coeff))


def log_lower(p):
    # log 2 > .69, floor(log2(p^32)) is an exact bit length calculation.
    return Q(69*((p**32).bit_length()-1), 3200)


def large_odd_exponents():
    ps = [p for p in PRIMES if 5 <= p <= 10000 and p%3 == 2]
    cube = sum((Q(1,p)-Q(1,10000))*log_lower(p) for p in ps)
    assert cube > Q(317,100)
    print("cube primes", len(ps), "integral lower bound", float(cube))
    ps = [p for p in PRIMES if 3 <= p <= 2000]
    contrib = {p:(Q(1,p)-Q(1,10000))*log_lower(p) for p in ps}
    # k=2003 stands for all prime k>2000.
    scores = [(sum(contrib[p] for p in ps if p%k not in (0,1)),k)
              for k in PRIMES if 5 <= k <= 2003]
    bound, worst = min(scores)
    assert bound > 4
    print("k>=5 lower bound", float(bound), "worst k", worst)


def small_odd_exponents():
    ks = [p for p in PRIMES if 3<=p<41]
    support = [p for p in PRIMES if 3<=p<=2000]
    allowed = {p:[k for k in ks if p%k not in (0,1)] for p in support}
    for parity in (0,1):
        f = 1
        t = {k:1 for k in ks}
        residual = []
        for n in range(1,10000):
            j = 2*n-parity
            f *= j
            r = j
            for p in support:
                if p>r:
                    break
                if r%p == 0:
                    w = 1
                    while r%p == 0:
                        r //= p
                        w *= p
                    for k in allowed[p]:
                        t[k] *= w
            # For odd prime k>=41, 3^(n//3) divides y-sign.
            if n>=3:
                assert (f+1).bit_length() <= 41*(n//3)
            else:
                assert f+1 < 2**41
            for k in ks:
                # y >= T-1, and z >= 2^(bit_length(z)-1) for z>=1.
                if (t[k]-1).bit_length() > 0 and k*((t[k]-1).bit_length()-1) >= (f+1).bit_length():
                    continue
                residual.append((n,k))
                for s in (-1,1):
                    z = f+s
                    if z >= 2:
                        assert floor_root(z,k)**k != z
        print("parity",parity,"small residual (n,k) pairs",len(residual),
              "largest n", max(n for n,k in residual))


def factor_small(z):
    out = {}
    for p in PRIMES:
        if p*p>z:
            break
        while z%p==0:
            out[p] = out.get(p,0)+1
            z//=p
    if z>1:
        assert z<20000**2 and all(z%d for d in range(2,math.isqrt(z)+1))
        out[z] = out.get(z,0)+1
    return out


def factorial_pairs():
    from bisect import bisect_right
    candidates, full, checked = [], [], 0
    for m in range(2,6000):
        ix = bisect_right(PRIMES,m//2)
        q = PRIMES[ix]
        assert q<=m
        s = math.prod(PRIMES[ix:bisect_right(PRIMES,m)])
        z = 1
        for n in range(m+1,2*q):
            z = z*n%s
            for sign in (-1,1):
                checked += 1
                if (z+sign)%s==0:
                    candidates.append((n,m,sign))
                    a = math.factorial(n)+sign*math.factorial(m)
                    fac = factor_small(a)
                    assert math.prod(p**e for p,e in fac.items())==a
                    if min(fac.values())>=2:
                        full.append((n,m,sign))
                    print(n,m,sign,a,fac)
    assert set(full)=={(3,2,-1),(3,2,1),(5,4,1),(13,10,-1)}
    assert len(candidates)==7
    print("tested triples",checked,"candidates",len(candidates),"powerful",len(full))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O")
    weights()
    large_odd_exponents()
    small_odd_exponents()
    factorial_pairs()
    print("All checks passed.")

