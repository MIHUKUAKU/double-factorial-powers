// Finite square certificate for x!! + 1. C++17, standard library only.
// clang++ -O3 -std=c++17 check-double-factorial-18.cpp -o /tmp/double18
// /tmp/double18          (optional: /tmp/double18 200000000)
// Start at a different prime for an independent cross-check.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using u32=std::uint32_t;
using u64=std::uint64_t;
bool is_prime(u32 p) {
    if (p<2) return false;
    for (u64 d=2; d*d<=p; ++d) if (p%d==0) return false;
    return true;
}
bool square_residue(u64 x,u32 p) {
    x%=p;
    if (x==0) return true;
    u64 a=1;
    for(u32 e=(p-1)/2;e;e>>=1) {
        if(e&1) a=a*x%p;
        x=x*x%p;
    }
    return a==1;
}
bool check(bool odd, u32 start) {
    const u32 end=odd ? 100000000u : 100000u;
    const u32 mod=65536;
    std::vector<unsigned char> sq(mod);
    for(u64 j=0; j<mod; ++j) sq[j*j%mod]=1;
    std::vector<u32> rows;
    u64 f=1;
    for(u32 n=1;n<end;++n) {
        f=f*(2*n-odd)%mod;
        if (sq[(f+1)%mod]) rows.push_back(n);
    }
    std::cout << (odd ? "odd" : "even") << " n from 1 through " << end-1
              << "\nmodulus,remaining\n" << mod << ',' << rows.size() << "\n";
    const std::vector<u32> expected{2,3};
    unsigned used=0;
    for(u32 p=start+1;rows.size()>2 && used<60 && p<1001000000u; p+=2) {
        if(!is_prime(p)) continue;
        ++used;
        u64 g=1;
        std::vector<u32> kept;
        std::size_t index=0;
        for(u32 j=1; j<=rows.back(); ++j) {
            g=g*(2*j-odd)%p;
            if(j==rows[index]) {
                if(square_residue(g+1,p)) kept.push_back(j);
                ++index;
            }
        }
        rows.swap(kept);
        std::cout << p << ',' << rows.size() << std::endl;
    }
    if(rows!=expected) return false;
    for(u32 n : rows) {
        u64 z=1;
        for(u32 j=1;j<=n;++j) z*=2*j-odd;
        u64 y=2;
        while(y*y<z+1) ++y;
        if(y*y!=z+1) return false;
        std::cout << "x=" << 2*n-odd << " y=" << y << "\n";
    }
    return true;
}
int main(int argc,char**argv) {
    auto start=argc>1 ? std::strtoull(argv[1],nullptr,10) : 300000000ULL;
    if(start<200000000 || start>1000000000 || start%2) return 2;
    return check(false,start) && check(true,start) ? 0:1;
}

