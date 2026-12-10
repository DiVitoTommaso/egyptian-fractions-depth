// Exact Erdős–Straus depth d_4(p) for all primes p <= N.
// depth 0 is decided by Proposition 4.1; deeper depths by Rav's criterion on the reduced fraction
// r/(p x) with r = 3 + 4t, x = x0 + t, using the set of divisor residues mod a (a <= 4t+3, small).
use std::env;
use std::fs::File;
use std::io::Write;

fn gcd(mut a: u64, mut b: u64) -> u64 { while b != 0 { let t = a % b; a = b; b = t; } a }

fn factor(mut x: u64, spf: &[u32], out: &mut Vec<(u64, u32)>) {
    out.clear();
    while x > 1 {
        let q = spf[x as usize] as u64;
        let mut e = 0;
        while x % q == 0 { x /= q; e += 1; }
        out.push((q, e));
    }
}

/// true if r/(p x) is a sum of two unit fractions (Rav, exact).
fn depth_ok(p: u64, x: u64, r: u64, spf: &[u32], fx: &mut Vec<(u64, u32)>, s: &mut Vec<bool>, ns: &mut Vec<bool>) -> bool {
    let g = gcd(r, x); // gcd(r, p) = 1 since p > r
    let a = (r / g) as usize;
    if a == 1 { return true; }
    factor(x, spf, fx);
    // factorization of b = p * x / g
    let mut gg = g;
    let mut bf: Vec<(u64, u32)> = Vec::with_capacity(fx.len() + 1);
    for &(q, e) in fx.iter() {
        let mut e2 = e;
        while e2 > 0 && gg % q == 0 { gg /= q; e2 -= 1; }
        if e2 > 0 { bf.push((q, e2)); }
    }
    bf.push((p, 1));
    s.clear(); s.resize(a, false); s[1 % a] = true;
    for &(q, e) in bf.iter() {
        ns.clear(); ns.extend_from_slice(s);
        let qm = (q % a as u64) as usize;
        for v in 0..a {
            if !s[v] { continue; }
            let mut cur = v;
            for _ in 0..e { cur = cur * qm % a; ns[cur] = true; }
        }
        std::mem::swap(s, ns);
    }
    for v in 0..a { if s[v] && s[(a - v) % a] { return true; } }
    false
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let n: u64 = args[1].parse().unwrap();
    let tcap: u64 = 200_000;
    let xmax = (n / 4 + tcap + 10) as usize;
    eprintln!("sieving spf up to {}", xmax);
    let mut spf = vec![0u32; xmax + 1];
    let mut i = 2usize;
    while i <= xmax {
        if spf[i] == 0 {
            spf[i] = i as u32;
            if (i as u64) * (i as u64) <= xmax as u64 {
                let mut j = i * i;
                while j <= xmax { if spf[j] == 0 { spf[j] = i as u32; } j += i; }
            }
        }
        i += 1;
    }
    eprintln!("sieving primes up to {}", n);
    // odd-only bit sieve: index k <-> 2k+1
    let half = (n / 2 + 1) as usize;
    let mut comp = vec![0u64; half / 64 + 1];
    let mut k = 1usize;
    while (2 * k + 1) * (2 * k + 1) <= n as usize {
        if comp[k >> 6] >> (k & 63) & 1 == 0 {
            let pp = 2 * k + 1;
            let mut j = (pp * pp) / 2;
            while j < half { comp[j >> 6] |= 1 << (j & 63); j += pp; }
        }
        k += 1;
    }
    let mut hist = vec![0u64; 64];
    let mut records: Vec<(u64, u64)> = Vec::new();
    let mut best = 0u64;
    let mut out = File::create(&args[2]).unwrap();
    let (mut fx, mut s, mut ns) = (Vec::new(), Vec::new(), Vec::new());
    let mut f0 = Vec::new();
    let mut p = 13u64;
    while p <= n {
        let kk = (p / 2) as usize;
        if comp[kk >> 6] >> (kk & 63) & 1 == 0 {
            let mut d = 0u64;
            if p % 12 == 1 {
                let x0 = (p + 3) / 4;
                factor(x0, &spf, &mut f0);
                if f0.iter().all(|&(q, _)| q % 3 == 1) {
                    // depth >= 1 by Proposition 4.1
                    let mut t = 1u64;
                    loop {
                        if t > tcap { panic!("depth cap exceeded at p={}", p); }
                        if depth_ok(p, x0 + t, 3 + 4 * t, &spf, &mut fx, &mut s, &mut ns) { break; }
                        t += 1;
                    }
                    d = t;
                    writeln!(out, "{} {}", p, d).unwrap();
                }
            }
            hist[(d as usize).min(63)] += 1;
            if d > best { best = d; records.push((p, d)); eprintln!("record p={} depth={}", p, d); }
        }
        p += 2;
    }
    println!("histogram (depth: count): {:?}", hist.iter().enumerate().filter(|(_, &c)| c > 0).collect::<Vec<_>>());
    println!("records: {:?}", records);
}
