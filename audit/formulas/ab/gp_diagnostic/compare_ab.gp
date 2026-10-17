default(realprecision,80);
/* Allow the PARI stack to grow when needed. parisizemax is a cap rather
   than an immediate allocation; left-edge evaluations are also chunked. */
default(parisizemax,3*10^9);
default(parisize,64*10^6);

bt(n,t)=return(n^((t/4)*log(n)));
btL(n,t)=return(n^((t/4)*log(n)));


/* ================================================================
   DIRICHLET L-FUNCTION PARAMETERS
   ================================================================ */

alpha1L(s,L_m,char_parity)=return((1/2)*log(L_m*(s+char_parity)/(2*Pi))-1/(2*(s+char_parity)));

alpha1Lprime(s,char_parity)=return(1/(2*(s+char_parity))+1/(2*(s+char_parity)^2));

M0L(s,L_m,char_parity)=return((L_m/Pi)^((s+char_parity)/2)*sqrt(2*Pi)*exp(((s+char_parity-1)/2)*log((s+char_parity)/2)-(s+char_parity)/2));

MtL(s,t,L_m,char_parity)=return(exp((t/4)*alpha1L(s,L_m,char_parity)^2)*M0L(s,L_m,char_parity));

splusL(x,y)=return((1+y-I*x)/2);

sminusL(x,y)=return((1-y+I*x)/2);

splusbarL(x,y)=return((1+y+I*x)/2);


/* ================================================================
   RIEMANN-SIEGEL TRUNCATION
   ================================================================ */

deltaL(x,t,L_m)=return(sqrt(L_m*(x+Pi*t/4)/(4*Pi)));

ML(x,t,L_m)=return(floor(deltaL(x,t,L_m)));


/* ================================================================
   s_* , kappa and gamma
   ================================================================ */

sstarL(x,y,t,L_m,char_parity)={my(s=splusL(x,y));return(s+(t/2)*alpha1L(s,L_m,char_parity));}

kappaL(x,y,t,L_m,char_parity)={my(sp=splusL(x,y),sm=sminusL(x,y),spbar=splusbarL(x,y));return((t/2)*(alpha1L(sm,L_m,char_parity)-alpha1L(spbar,L_m,char_parity)));}

gammaL(x,y,t,L_m,char_parity)={my(sp=splusL(x,y),sm=sminusL(x,y));return(MtL(sm,t,L_m,char_parity)/MtL(sp,t,L_m,char_parity));}

AL(x,L_m)=return(log((L_m*x)/(4*Pi))+Pi/2+4/(x-2));

CL(x,t)=return(1/2+t/(4*(x-2)));

DL(x)=return(Pi/2+4/(x-2));


/* ================================================================
   VECTOR / MATRIX UTILITIES
   ================================================================ */

taylorvec(xval,nterms)={my(resvec=vector(nterms));resvec[1]=1;for(ctr=1,nterms-1,resvec[ctr+1]=resvec[ctr]*xval/ctr);return(resvec);}

powervec(val,nterms)={my(resvec=vectorv(nterms));resvec[1]=1;for(ctr=1,nterms-1,resvec[ctr+1]=resvec[ctr]*val);return(resvec);}

powermat(valvec,nterms)={my(resmat=matrix(nterms,#valvec));for(j=1,#valvec,resmat[1,j]=1;for(i=2,nterms,resmat[i,j]=resmat[i-1,j]*valvec[j]));return(resmat);}

matet(xval,expterms,ttaylorterms)=return(mattranspose(taylorvec(xval,expterms))*taylorvec(xval^2/4,ttaylorterms));

mattovect(mat,tval)=return(vector(#mat[,1],i,mat[i,]*powervec(tval,#mat)));
vectoval(vctr,val)=return(vctr*powervec(val,#vctr));

vechorner(coeff,valvec)={my(n=#valvec,res=vector(n,j,0));for(i=1,#coeff,res=vecmul(res,valvec)+vector(n,j,coeff[i]));return(res);}

vecmul(v1,v2)=return(vector(#v1,i,v1[i]*v2[i]));

vecdiv(v1,v2)=return(vector(#v1,i,v1[i]/v2[i]));

adds(vctr,sclr)=return(vctr+vector(#vctr,i,sclr));
storedsumsL(X,taylorterms,L_m,chiL,t_ref)={my(M,H,n0,expo,finalmat);M=ML(X,t_ref,L_m);H=M;n0=ceil(H/2);X=X+1/2;expo=(-1+I*X)/2;finalmat=sum(h=1,H,chiL(h)*h^expo*matet(log(h/n0),taylorterms,taylorterms));X=X-1/2;return([n0,finalmat]);}
/* Same Taylor table, with the truncation length fixed by an M-subregion. */
storedsumsL_fixed(X,taylorterms,L_m,chiL,Mfixed)={my(H,n0,expo,finalmat);H=Mfixed;n0=ceil(H/2);X=X+1/2;expo=(-1+I*X)/2;finalmat=sum(h=1,H,chiL(h)*h^expo*matet(log(h/n0),taylorterms,taylorterms));X=X-1/2;return([n0,finalmat]);}
abbeff_multieval_symmetric_rectangle(X_val,y_val,t_val,num,storedsumsdata,L_m,char_parity)={my(X,y,t,num_clean,M,thtarr,zarr,s,ss_expo,sarr,npoints,n0,matb,logtn0,vecbt,bexpo,aexpo,afac,bsums,asums,ests,wind_num,minmodabb,detailed);t=real(t_val);X=real(X_val);y=real(y_val);num_clean=floor(num);X=X+1/2;M=ML(X,t,L_m);thtarr=I*vector(num_clean-1,v,-1/2+(v-1)/(num_clean-1))/2;zarr=vector(num_clean-1,v,y+(1-y)*(v-1)/(num_clean-1))/2;s=(1+I*X)/2;ss_expo=conj(s);sarr=concat([adds(-zarr,s-I/4),adds(thtarr,s-1/2),adds(zarr,s-(1+y)/2+I/4),adds(-thtarr,s-y/2)]);npoints=#sarr;[n0,matb]=storedsumsdata;logtn0=(t/2)*log(n0);logtn0=vector(npoints,j,logtn0);vecbt=Vecrev(mattovect(matb,t));bexpo=vector(npoints,v,-(t/2)*alpha1L(1-sarr[v],L_m,char_parity)-(1-sarr[v])+ss_expo);aexpo=vector(npoints,v,-(t/2)*alpha1L(conj(sarr[v]),L_m,char_parity)-conj(sarr[v])+ss_expo);afac=vector(npoints,v,exp((t/4)*(alpha1L(sarr[v],L_m,char_parity)^2-alpha1L(1-sarr[v],L_m,char_parity)^2))*M0L(sarr[v],L_m,char_parity)/M0L(1-sarr[v],L_m,char_parity));bsums=vecmul(n0^(bexpo+logtn0/2),vechorner(vecbt,bexpo+logtn0));asums=conj(vecmul(n0^(aexpo+logtn0/2),vechorner(vecbt,aexpo+logtn0)));ests=bsums+vecmul(afac,asums);wind_num=(vecsum(arg(vecdiv(ests[1..npoints-1],ests[2..npoints])))+arg(ests[npoints]/ests[1]))/(2*Pi);minmodabb=vecmin(abs(ests));detailed=matconcat([-I*adds(2.0*sarr,-1.0);ests])~;X=X-1/2;return([wind_num,minmodabb,detailed]);}


/* Evaluate only points on x=X. The full rectangle-boundary routine above
   allocates four sides at once; this helper handles an arbitrary y-vector. */
abbeff_multieval_left_edge(X_val,yvals,t_val,storedsumsdata,L_m,char_parity)={my(X,t,M,n0,matb,npoints,zarr,s,ss_expo,sarr,logtn0,vecbt,bexpo,aexpo,afac,bsums,asums,ests);t=real(t_val);X=real(X_val)+1/2;M=ML(X,t,L_m);[n0,matb]=storedsumsdata;npoints=#yvals;zarr=vector(npoints,v,yvals[v]/2);s=(1+I*X)/2;ss_expo=conj(s);sarr=adds(-zarr,s-I/4);logtn0=vector(npoints,j,(t/2)*log(n0));vecbt=Vecrev(mattovect(matb,t));bexpo=vector(npoints,v,-(t/2)*alpha1L(1-sarr[v],L_m,char_parity)-(1-sarr[v])+ss_expo);aexpo=vector(npoints,v,-(t/2)*alpha1L(conj(sarr[v]),L_m,char_parity)-conj(sarr[v])+ss_expo);afac=vector(npoints,v,exp((t/4)*(alpha1L(sarr[v],L_m,char_parity)^2-alpha1L(1-sarr[v],L_m,char_parity)^2))*M0L(sarr[v],L_m,char_parity)/M0L(1-sarr[v],L_m,char_parity));bsums=vecmul(n0^(bexpo+logtn0/2),vechorner(vecbt,bexpo+logtn0));asums=conj(vecmul(n0^(aexpo+logtn0/2),vechorner(vecbt,aexpo+logtn0)));ests=bsums+vecmul(afac,asums);return(ests);}


/* ================================================================
   GENERAL CONDUCTOR CONFIGURATION
   ================================================================ */

CODE_OUTPUT_ROOT = "/Users/vicentesalinas/Desktop/Polymath/dbn-dirichlet-private/audit/formulas/ab/gp_diagnostic";
REGION_A_MOVING = 1; /* Set to 0 in the candidate file for the fixed enclosing box. */
D_CAP = 1; /* Default for old configurations; exporter overwrites this. */
read(Str(CODE_OUTPUT_ROOT,"/selected_candidate.gp"));
/* selected_candidate.gp is written by 03_export_gp_config.py. It defines
   m (conductor), d (fundamental discriminant), X, y0, t0, and D_CAP. */
E_TERMS = 50;
TARGET_INTERP = 0.01;
ETA_NUM = 10^(-8);
/* ETA_NUM is the total per-evaluation tolerance stipulated in the current
   numerical section; it must cover Taylor truncation and all evaluation
   errors. PARI realprecision alone is not an interval certificate. */
/* Absolute output root: GP otherwise resolves relative paths from its
   startup directory, which may be the user's home directory. */
char_parity = (1-kronecker(d,-1))/2;
chi_m(n) = kronecker(d,n);

/* Direct O(M) evaluation, used only to cross-check the Taylor evaluator
   at a few points before trusting the fast boundary table. */
abbeff_direct(x,y,t,L_m,char_parity,chiL) = {
  my(M,sp,sm,gam,sum1,sum2);
  M=ML(x,t,L_m);
  sp=sstarL(x,y,t,L_m,char_parity);
  sm=sstarL(-x,-y,t,L_m,char_parity);
  gam=gammaL(x,y,t,L_m,char_parity);
  sum1=sum(n=1,M,chiL(n)*btL(n,t)*n^(-sp));
  sum2=sum(n=1,M,chiL(n)*btL(n,t)*n^(-sm));
  return(sum1+gam*sum2);
}

/* Direct finite-sum value for a specified continued truncation branch. */
abbeff_direct_M(x,y,t,L_m,char_parity,chiL,Mfixed) = {
  my(sp,sm,gam,sum1,sum2);
  sp=sstarL(x,y,t,L_m,char_parity);
  sm=sstarL(-x,-y,t,L_m,char_parity);
  gam=gammaL(x,y,t,L_m,char_parity);
  sum1=sum(n=1,Mfixed,chiL(n)*btL(n,t)*n^(-sp));
  sum2=sum(n=1,Mfixed,chiL(n)*btL(n,t)*n^(-sm));
  return(sum1+gam*sum2);
}

/* This is the lower bound for Re(s_*^L(+)) from Proposition magnitudes. */
sigma_plus_lower(x,y,t,m) =
  (1+y)/2 + (t/4)*log(m*x/(4*Pi)) - ((3+y)*t)/(2*x^2);

/* The logarithmic estimate in Theorem C0_uniform, with an upward-rounded
   value of Euler's constant. This avoids an E_1 implementation in GP. */
Bstar_upper(m) = {
  my(gamma_upper);
  gamma_upper = 0.577215664901533;
  return(exp(Pi/(4*m))*sqrt(m)*(
    eulerphi(m)/(2*sqrt(2)*m)
    +(1 + 0.5*log(2*Pi*m) + 0.5*gamma_upper + log(2))/Pi
    +sqrt(2)*exp(-2*Pi*m)/(2*Pi^2*sqrt(m))
  ));
}

S_phase(y) =
  (27/4)*(3^y + 3^(-y)) + (5/(4*sqrt(2)))*(2^(y/2) + 2^(-y/2));

/* Uniform e_C bound for y in [y0,1]. The leading power is bounded at y0;
   lambda_+ is maximal at y=1, lambda_- at y=y0, and S(y) at y=1. */
eC_uniform_y_bound(x,y0,t,m) = {
  my(q,ell,Tp,D0,V,Kfac,S1,lambda_plus_1,lambda_minus_1);
  q = m*x/(4*Pi);
  ell = log(q);
  Tp = x/2 + Pi*t/8;
  D0 = x/2 - 5/4;
  V = sqrt(Tp/7.49)-3/2;
  Kfac = exp((sqrt(ell^2+Pi^2/4)/4+1.54)/(x-5/2));
  S1 = S_phase(1);
  lambda_plus_1 = 25/(24*D0);
  lambda_minus_1 = (12*((1-y0)/2)^2+13)/(24*D0);
  return(Kfac*(m*Tp/(2*Pi))^(-(1+y0)/4)*exp(-t*ell^2/16)
    *(Bstar_upper(m)*(exp(lambda_plus_1)+exp(lambda_minus_1))
      +(2*eulerphi(m)/(5*V))*exp(2/D0)*S1));
}

/* Returns [e_A,e_B,e_{C,0}] at (x,y,t), using the termwise e_A,e_B
   bounds and the sigma-separated e_{C,0} bound. */
error_bounds_new(x,y,t,m) = {
  my(M,q,ell,sig,am,gamma_bound,kappa_bound,eta,ln,term,eA,eB,
     Tp,D0,V,Kfac,sigp,sigm,lamp,lamm,Sval,eC,n);
  M = ML(x,t,m);
  q = m*x/(4*Pi);
  ell = log(q);
  sig = sigma_plus_lower(x,y,t,m);
  am = 0.002 + log(m)/3800;
  gamma_bound = exp(am*y)*q^(-y/2);
  kappa_bound = t*y/(2*(x-2));
  eA = 0;
  eB = 0;
  for(n=1,M,
    ln = log(q/n^2);
    eta = exp(((t^2/16)*ln^2 + log(m)/2250 + 1.3)/(x-5/2)) - 1;
    term = btL(n,t)*n^(-sig)*eta;
    eB += term;
    eA += n^y*term;
  );
  eA *= gamma_bound*M^kappa_bound;

  Tp = x/2 + Pi*t/8;
  D0 = x/2 - 5/4;
  V = sqrt(Tp/7.49) - 3/2;
  Kfac = exp((sqrt(ell^2 + Pi^2/4)/4 + 1.54)/(x-5/2));
  sigp = (1+y)/2;
  sigm = (1-y)/2;
  lamp = (12*sigp^2 + 13)/(24*D0);
  lamm = (12*sigm^2 + 13)/(24*D0);
  Sval = S_phase(y);
  eC = Kfac*(m*Tp/(2*Pi))^(-(1+y)/4)*exp(-t*ell^2/16)
       *(Bstar_upper(m)*(exp(lamp)+exp(lamm))
         +(2*eulerphi(m)/(5*V))*exp(2/D0)*Sval);
  return([eA,eB,eC]);
}

/* Uniform e_A+e_B majorant for every y in [y0,1]. The coefficient t^2/16
   is kept explicit here, since t0=0.3 exceeds the old table's t0<=0.2. */
eAB_uniform_bound(x,y0,t,m) = {
  my(q,ell,theta,d,delta,am,Gmax);
  q = m*x/(4*Pi);
  ell = log(q);
  theta = (1-y0)/2 + (3+y0)*t/(2*x^2);
  d = ((t^2/16)*ell^2 + log(m)/2250 + 1.3)/(x-5/2);
  delta = sqrt(q*(1+Pi*t/(4*x)));
  am = 0.002 + log(m)/3800;
  Gmax = exp(am + log(1+Pi*t/(4*x))/2
             + t*log(delta)/(2*(x-2)));
  return((exp(d)-1)*(1+Gmax)*(1+(delta^theta-1)/theta));
}

/* Uniform bound for |partial_z f_t^L(X+iy)|, y0 <= y <= 1.
   This is obtained directly from Lemma derivative_bounds_L, using the
   monotonicity in y of the lower bound for Re(s_*^L(+)). */
Dz_edge_bound(x,y0,t,m,M) = {
  my(q,ell,delta,am,sig0,sig1,C,A,gcoef,Gmax,D1,D2,n);
  q = m*x/(4*Pi);
  ell = log(q);
  delta = deltaL(x,t,m);
  am = 0.002 + log(m)/3800;
  sig0 = sigma_plus_lower(x,y0,t,m);
  sig1 = sigma_plus_lower(x,1,t,m);
  C = 1/2 + t/(4*(x-2));
  A = ell + Pi/2 + 4/(x-2);
  gcoef = am - ell/2 + (t/(2*(x-2)))*log(delta);
  Gmax = exp(max(gcoef*y0,gcoef));
  D1 = 0;
  D2 = 0;
  for(n=1,M,
    D1 += btL(n,t)*n^(-sig0)*log(n);
    D2 += btL(n,t)*n^(1-sig1)
          *(t*log(n)/(4*(x-2)) + C*A);
  );
  return(C*D1 + Gmax*D2);
}

/* Evaluate the FULL region-(b) left edge x=X, y0 <= y <= D_CAP, at t=t0.
   This is independent of the shorter moving-region-(a) final-time edge. */
compute_left_edge(m,X,y0,t0,target_interp) = {
  my(char_parity,Medge,Dz,Nseg,data,dy,rad,ytop,
     filename,summaryfile,outdir,j,yj,fhat,af,ang,err,La,La_j,psi_a,phi_a,
     minmargin,eAB_left,eC_left,eps_left,check_j,check_indices,
     max_direct_diff,f_direct,samples,CHUNK,ystart,ystop,yvals,fvals,k);
  char_parity = (1-kronecker(d,-1))/2;
  ytop = D_CAP;
  /* This is the single final-time edge x=X. Its truncation is M(X,t0);
     it need not agree with M at t=0 or at the opposite edge. */
  Medge = ML(X,t0,m);

  Dz = Dz_edge_bound(X,y0,t0,m,Medge);
  Nseg = max(64,ceil(Dz*(ytop-y0)/(2*target_interp)));
  dy = (ytop-y0)/Nseg;
  rad = Dz*dy/2 + ETA_NUM;

  print("m = ",m,"; parity a = ",char_parity,
        "; X = ",X,"; M = ",Medge);
  print("Uniform derivative bound Dz = ",Dz);
  print("Number of vertical subintervals = ",Nseg,
        "; interpolation/evaluation radius = ",rad);
  data = storedsumsL(X,E_TERMS,m,chi_m,t0);
  samples = vector(Nseg+1);
  CHUNK = 128;
  ystart = 1;
  while(ystart<=Nseg+1,
    ystop = min(Nseg+1,ystart+CHUNK-1);
    yvals = vector(ystop-ystart+1,k,y0+(ytop-y0)*(ystart+k-2)/Nseg);
    fvals = abbeff_multieval_left_edge(X,yvals,t0,data,m,char_parity);
    for(k=1,#fvals,samples[ystart+k-1]=fvals[k]);
    ystart = ystop+1;
  );

  /* Compare the fast Taylor evaluation with the defining finite sums at
     three points on the left edge. This is a diagnostic, not a proof of
     the global evaluation tolerance. */
  check_indices = [1,ceil((Nseg+1)/2),Nseg+1];
  max_direct_diff = 0;
  for(check_j=1,3,
    j = check_indices[check_j];
    yj = y0+(ytop-y0)*(j-1)/Nseg;
    f_direct = abbeff_direct(X,yj,t0,m,char_parity,chi_m);
    max_direct_diff = max(max_direct_diff,abs(f_direct-samples[j]));
  );
  print("Max fast/direct-sum discrepancy at 3 points = ",max_direct_diff);

  La = 10^100;
  psi_a = 0;
  minmargin = 10^100;
  eAB_left = eAB_uniform_bound(X,y0,t0,m);
  /* The bound is uniform on the full region-(b) edge y0 <= y <= 1. */
  eC_left = eC_uniform_y_bound(X,y0,t0,m);
  eps_left = eAB_left+eC_left;
  outdir = Str(CODE_OUTPUT_ROOT,"/gp_region_a_left_edge");
  system(Str("mkdir -p '",outdir,"'"));
  filename = Str(outdir,"/left_edge_m",m,"_d",d,".csv");
  summaryfile = Str(outdir,"/summary_m",m,"_d",d,".csv");
  write(filename,"j,y,Re_f,Im_f,abs_f,arg_f,eAB_uniform,eC0_uniform,eTotal,radius,modulus_lower,phase_upper");

  /* Process the sampled left edge. */
  for(j=1,Nseg+1,
    yj = y0+(ytop-y0)*(j-1)/Nseg;
    fhat = samples[j];
    af = abs(fhat);
    if(af <= rad,
       La_j = af-rad;
       ang = Pi;
    ,
       La_j = af-rad;
       ang = abs(arg(fhat)) + asin(rad/af);
    );
    err = eps_left;
    La = min(La,La_j);
    psi_a = max(psi_a,ang);
    minmargin = min(minmargin,af-rad-err);
    write(filename,Str(j-1,",",yj,",",real(fhat),",",imag(fhat),",",
         af,",",arg(fhat),",",eAB_left,",",eC_left,",",
         err,",",rad,",",La_j,",",ang));
  );

  /* The Euler-product subsection denotes this phase bound by psi_a.
     phi_a is provided as an alias if that notation is preferred. */
  phi_a = psi_a;
  print("L_a (uniform lower bound for |f_t0^L(X+iy)|) = ",La);
  print("psi_a (uniform upper bound for |arg f_t0^L(X+iy)|) = ",psi_a);
  print("phi_a (same phase bound, alternate notation) = ",phi_a);
  print("Uniform left-edge bound eA+eB+eC0 <= ",eps_left,
        " (eAB envelope = ",eAB_left,", uniform eC0 = ",eC_left,")");
  print("Minimum sampled margin |f|-r-eA-eB-eC0 = ",minmargin);
  if(minmargin>0,
    print("RESULT: the floating-point left-edge margin is positive."),
    print("RESULT: the floating-point left-edge margin is not positive; this filter fails."));
  print("Sampled left-edge data written to ",filename);
  write(summaryfile,"m,X,y0,t0,M,Dz,Nseg,L_a,psi_a,eAB_uniform,eC0_uniform,uniform_epsilon_left,min_sampled_margin");
  write(summaryfile,Str(m,",",X,",",y0,",",t0,",",Medge,",",Dz,",",Nseg,",",
       La,",",psi_a,",",eAB_left,",",eC_left,",",eps_left,",",minmargin));
  print("Summary written to ",summaryfile);
  return([La,psi_a,eAB_left,eC_left,minmargin,Nseg]);
}

/* ================================================================
   FULL BOUNDARY WINDING AND TIME CONTINUATION
   ================================================================ */

/* Evaluate f_{t,M}^L at arbitrary physical points z=x+iy, expanding around
   the common centre X_ref+1/2. The caller supplies the Taylor table for the
   fixed-M stripe currently being checked. */
abbeff_multieval_points(X_ref,xvals,yvals,t_val,storedsumsdata,L_m,char_parity)={
  my(t,xref,npoints,n0,matb,s,ss_expo,sarr,logtn0,vecbt,bexpo,aexpo,
     afac,bsums,asums,ests);
  t=real(t_val); xref=real(X_ref)+1/2; npoints=#xvals;
  [n0,matb]=storedsumsdata;
  s=(1+I*xref)/2; ss_expo=conj(s);
  sarr=vector(npoints,v,(1-yvals[v]+I*xvals[v])/2);
  logtn0=vector(npoints,v,(t/2)*log(n0));
  vecbt=Vecrev(mattovect(matb,t));
  bexpo=vector(npoints,v,-(t/2)*alpha1L(1-sarr[v],L_m,char_parity)
                         -(1-sarr[v])+ss_expo);
  aexpo=vector(npoints,v,-(t/2)*alpha1L(conj(sarr[v]),L_m,char_parity)
                         -conj(sarr[v])+ss_expo);
  afac=vector(npoints,v,
    exp((t/4)*(alpha1L(sarr[v],L_m,char_parity)^2
             -alpha1L(1-sarr[v],L_m,char_parity)^2))
      *M0L(sarr[v],L_m,char_parity)/M0L(1-sarr[v],L_m,char_parity));
  bsums=vecmul(n0^(bexpo+logtn0/2),vechorner(vecbt,bexpo+logtn0));
  asums=conj(vecmul(n0^(aexpo+logtn0/2),vechorner(vecbt,aexpo+logtn0)));
  ests=bsums+vecmul(afac,asums);
  return(ests);
}

/* Counterclockwise boundary, with nseg equal pieces on each side. Each
   corner occurs once; the last point is joined back to the first. */
rectangle_boundary_points(X_val,y_val,nseg)={
  my(N,xvals,yvals,k,u,idx);
  N=4*nseg; xvals=vector(N); yvals=vector(N);
  for(k=1,nseg,
    u=(k-1)/nseg;
    idx=k;             xvals[idx]=X_val+u;       yvals[idx]=y_val;
    idx=nseg+k;        xvals[idx]=X_val+1;       yvals[idx]=y_val+(1-y_val)*u;
    idx=2*nseg+k;      xvals[idx]=X_val+1-u;     yvals[idx]=1;
    idx=3*nseg+k;      xvals[idx]=X_val;         yvals[idx]=1-(1-y_val)*u;
  );
  return([xvals,yvals]);
}

/* Boundary of a moving M-stripe clipped to
   [X,X+sqrt(D_CAP^2-y0^2)] x [Y(t),U(t)]. */
rectangle_boundary_points_interval(xleft,xright,ylow,yhigh,nseg)={
  my(N,xvals,yvals,k,u,idx);
  N=4*nseg; xvals=vector(N); yvals=vector(N);
  for(k=1,nseg,
    u=(k-1)/nseg;
    idx=k;             xvals[idx]=xleft+u*(xright-xleft); yvals[idx]=ylow;
    idx=nseg+k;        xvals[idx]=xright; yvals[idx]=ylow+(yhigh-ylow)*u;
    idx=2*nseg+k;      xvals[idx]=xright-u*(xright-xleft); yvals[idx]=yhigh;
    idx=3*nseg+k;      xvals[idx]=xleft; yvals[idx]=yhigh-(yhigh-ylow)*u;
  );
  return([xvals,yvals]);
}

eval_rectangle_boundary(X_val,y_val,t_val,nseg,storedsumsdata,L_m,char_parity,chunk_size)={
  my(points,xvals,yvals,N,vals,start,stop,k,xc,yc,vc);
  points=rectangle_boundary_points(X_val,y_val,nseg);
  xvals=points[1]; yvals=points[2]; N=#xvals; vals=vector(N);
  start=1;
  while(start<=N,
    stop=min(N,start+chunk_size-1);
    xc=vector(stop-start+1,k,xvals[start+k-1]);
    yc=vector(stop-start+1,k,yvals[start+k-1]);
    vc=abbeff_multieval_points(X_val,xc,yc,t_val,storedsumsdata,
                               L_m,char_parity);
    for(k=1,#vc,vals[start+k-1]=vc[k]);
    start=stop+1;
  );
  return(vals);
}

eval_interval_boundary(X_val,xleft,xright,ylow,yhigh,t_val,nseg,storedsumsdata,L_m,char_parity,chunk_size)={
  my(points,xvals,yvals,N,vals,start,stop,k,xc,yc,vc);
  points=rectangle_boundary_points_interval(xleft,xright,ylow,yhigh,nseg);
  xvals=points[1]; yvals=points[2]; N=#xvals; vals=vector(N);
  start=1;
  while(start<=N,
    stop=min(N,start+chunk_size-1);
    xc=vector(stop-start+1,k,xvals[start+k-1]);
    yc=vector(stop-start+1,k,yvals[start+k-1]);
    vc=abbeff_multieval_points(X_val,xc,yc,t_val,storedsumsdata,
                               L_m,char_parity);
    for(k=1,#vc,vals[start+k-1]=vc[k]);
    start=stop+1;
  );
  return(vals);
}

/* Return max over the four corners of the (y,t)-rectangle of the two
   positive summand majorants occurring in Lemma derivative_bounds_L.
   Their logarithms are bilinear in y and t, so the maximum is attained at
   a corner. Keeping the gamma and n^y factors together is substantially
   sharper than bounding their maxima separately. */
max_weight_plus(n,x,y0,tlo,thi,m)={
  my(q,ell,ln,wmax,y,t,sig,lw,iy,it);
  q=m*x/(4*Pi); ell=log(q); ln=log(n); wmax=-1e100;
  for(iy=1,2,
    y=if(iy==1,y0,1);
    for(it=1,2,
      t=if(it==1,tlo,thi);
      sig=sigma_plus_lower(x,y,t,m);
      lw=(t/4)*ln^2-sig*ln;
      wmax=max(wmax,lw);
    );
  );
  return(exp(wmax));
}

max_weight_gamma(n,x,y0,tlo,thi,m,M)={
  my(q,ell,ln,am,wmax,y,t,sig,lw,iy,it);
  q=m*x/(4*Pi); ell=log(q); ln=log(n);
  am=0.002+log(m)/3800; wmax=-1e100;
  for(iy=1,2,
    y=if(iy==1,y0,1);
    for(it=1,2,
      t=if(it==1,tlo,thi);
      sig=sigma_plus_lower(x,y,t,m);
      lw=am*y-y*ell/2+t*y*log(M)/(2*(x-2))
         +y*ln+(t/4)*ln^2-sig*ln;
      wmax=max(wmax,lw);
    );
  );
  return(exp(wmax));
}

/* Uniform derivative bounds on [X,X+1] x [y0,1] x [tlo,thi].
   For q and sigma_+ we use x=X; for A_L we use the separate upper bound
   log(m(X+1)/(4pi))+pi/2+4/(X-2), and for C_L,D_L the lower x endpoint. */
derivative_bounds_rectangle(X_val,y_val,tlo,thi,L_m,M)={
  my(q,ell,A,C,D,Dz,Dt,n,ln,wplus,wgam,bz,bt);
  q=L_m*X_val/(4*Pi); ell=log(q);
  A=log(L_m*(X_val+1)/(4*Pi))+Pi/2+4/(X_val-2);
  C=1/2+thi/(4*(X_val-2));
  D=Pi/2+4/(X_val-2);
  if(A<=log(M),error("A_L upper bound must exceed log(M)."));
  Dz=0; Dt=0;
  for(n=1,M,
    ln=log(n);
    wplus=max_weight_plus(n,X_val,y_val,tlo,thi,L_m);
    wgam=max_weight_gamma(n,X_val,y_val,tlo,thi,L_m,M);
    bz=thi*ln/(4*(X_val-2))+C*A;
    bt=(ln*(A-ln)+(A-Pi/2)*D)/4;
    Dz+=C*wplus*ln+wgam*bz;
    Dt+=wplus*ln*(A-ln)/4+wgam*bt;
  );
  return([Dz,Dt]);
}

/* Argument-principle data for the polygon through the sampled values. */
winding_data(vals)={
  my(N,total,minmod,maxinc,inc,j,wraw,wint,wres);
  N=#vals; total=0; minmod=vecmin(abs(vals)); maxinc=0;
  if(minmod==0,error("A sampled boundary value is zero."));
  for(j=1,N-1,
    inc=arg(vals[j+1]/vals[j]);
    total+=inc; maxinc=max(maxinc,abs(inc));
  );
  inc=arg(vals[1]/vals[N]); total+=inc; maxinc=max(maxinc,abs(inc));
  wraw=total/(2*Pi); wint=round(wraw); wres=abs(wraw-wint);
  return([wraw,wint,wres,minmod,maxinc]);
}

region_a_delta(y0)=if(REGION_A_MOVING,sqrt(D_CAP^2-y0^2),D_CAP);
region_a_ylow(y0,tmax,t)=if(REGION_A_MOVING,sqrt(y0^2+2*(tmax-t)),y0);
region_a_yhigh(t)=if(REGION_A_MOVING,sqrt(D_CAP^2-2*t),D_CAP);

/* Time interval during which M is active somewhere in the actual
   moving region [X,X+sqrt(D_CAP^2-y0^2)]. */
region_a_cell_times(X_val,y0,tmax,L_m,Mfixed)={
  my(tlo,thi);
  tlo=max(0,(4/Pi)*(4*Pi*Mfixed^2/L_m-(X_val+region_a_delta(y0))));
  thi=min(tmax,(4/Pi)*(4*Pi*(Mfixed+1)^2/L_m-X_val));
  return([tlo,thi]);
}

region_a_cell_xbounds(X_val,y0,t,L_m,Mfixed)={
  my(xlo,xhi);
  xlo=max(X_val,4*Pi*Mfixed^2/L_m-Pi*t/4);
  xhi=min(X_val+region_a_delta(y0),4*Pi*(Mfixed+1)^2/L_m-Pi*t/4);
  if(xlo>xhi && xlo-xhi<10^(-35),xlo=(xlo+xhi)/2; xhi=xlo);
  if(xlo>xhi,error("Empty active M-stripe at its time endpoint."));
  return([xlo,xhi]);
}

/* Branch-uniform e_A+e_B bound for a fixed-M stripe.  The sum is taken
   through M, and each term is maximized over the x,t corners of the box. */
eAB_cell_bound(X_val,y0,tlo,thi,L_m,Mfixed)={
  my(q,ell,theta,d,am,Gmax,Mmax,n,ln,Hmax,ellx,t,eta,total,xi,ti);
  q=L_m*X_val/(4*Pi); ell=log(q);
  theta=(1-y0)/2+(3+y0)*thi/(2*X_val^2);
  d=((thi^2/16)*ell^2+log(L_m)/2250+1.3)/(X_val-5/2);
  am=0.002+log(L_m)/3800;
  Mmax=floor(sqrt(L_m*(X_val+1+Pi*thi/4)/(4*Pi)));
  Gmax=exp(am+log(1+Pi*thi/(4*X_val))/2
       +thi*log(Mmax)/(2*(X_val-2)));
  total=0;
  for(n=1,Mfixed,
    ln=log(n); Hmax=0;
    for(ti=1,2,
      t=if(ti==1,tlo,thi);
      for(xi=1,2,
        ellx=log(L_m*(X_val+(xi-1))/(4*Pi));
        Hmax=max(Hmax,-t*ln*(ellx-ln)/4);
      );
    );
    eta=exp(((thi^2/16)*(ell-2*ln)^2+log(L_m)/2250+1.3)/(X_val-5/2))-1;
    total+=n^(-1+theta)*exp(Hmax)*eta;
  );
  return((1+Gmax)*total);
}

/* The boundary speed is nondecreasing in time.  Its value at the right
   endpoint therefore bounds the full time interval. */
region_a_boundary_speed(y0,tmax,t)=if(REGION_A_MOVING,Pi/4+max(1/region_a_ylow(y0,tmax,t),1/sqrt(D_CAP^2-2*t)),Pi/4);

/* Verify one fixed-M stripe with an adaptive temporal mesh. */
compute_boundary_time_cell(m,X_val,y0,tmax,target_spatial,Mfixed,filename,summaryfile,parity)={
  my(times,tstart,tend,tcur,tnext,dt,xbounds,xleft,xright,derivs,Dz,Dt0,
     Dtfun,Dtpath,Nseg,spatial_radius,data,epsAB,epsC,eps_interval,epsC_interval,
     vals,stats,nodes,intervals,minmargin,windok,allok,max_winding_res,
     max_arg_inc,directdiff,points,xvals,yvals,check_ids,fdirect,j,k,
     available,certmargin,chunk_size,refine,path_speed);
  times=region_a_cell_times(X_val,y0,tmax,m,Mfixed);
  tstart=times[1]; tend=times[2];
  if(tstart>=tend,return([1,1,1e100,0,0,0,Mfixed,tstart,tend]));
  derivs=derivative_bounds_rectangle(X_val,y0,tstart,tend,m,Mfixed);
  Dz=derivs[1];
  derivs=derivative_bounds_rectangle(X_val,y0,tstart,tstart,m,Mfixed);
  Dt0=derivs[2];
  Nseg=max(64,ceil(Dz/(2*target_spatial)));
  spatial_radius=Dz/(2*Nseg);
  epsAB=eAB_cell_bound(X_val,y0,tstart,tend,m,Mfixed);
  data=storedsumsL_fixed(X_val,E_TERMS,m,chi_m,Mfixed);
  chunk_size=128; nodes=0; intervals=0; tcur=tstart;
  allok=1; windok=1; minmargin=1e100; max_winding_res=0;
  max_arg_inc=0; directdiff=0;
  print("Region-(a) M-cell ",Mfixed,": t in [",tstart,", ",tend,"]");
  print("  Dz = ",Dz,"; Dt(t_start) = ",Dt0,
        "; subdivisions/side = ",Nseg,
        "; spatial radius = ",spatial_radius,
        "; eAB(cell) = ",epsAB);
  while(1,
    xbounds=region_a_cell_xbounds(X_val,y0,tcur,m,Mfixed);
    xleft=xbounds[1]; xright=xbounds[2];
    vals=eval_interval_boundary(X_val,xleft,xright,
      region_a_ylow(y0,tmax,tcur),region_a_yhigh(tcur),
      tcur,Nseg,data,m,parity,chunk_size);
    stats=winding_data(vals); nodes+=1;
    max_winding_res=max(max_winding_res,stats[3]);
    max_arg_inc=max(max_arg_inc,stats[5]);
    if(stats[2]!=0 || stats[3]>10^(-20) || stats[5]>=Pi-10^(-10),windok=0);
    if(nodes==1 || tcur==tend,
      points=rectangle_boundary_points_interval(xleft,xright,
        region_a_ylow(y0,tmax,tcur),region_a_yhigh(tcur),Nseg);
      xvals=points[1]; yvals=points[2];
      check_ids=[1,Nseg+1,2*Nseg+1,3*Nseg+1];
      for(k=1,4,
        j=check_ids[k];
        fdirect=abbeff_direct_M(xvals[j],yvals[j],tcur,m,parity,chi_m,Mfixed);
        directdiff=max(directdiff,abs(fdirect-vals[j]));
      );
    );
    epsC=eC_uniform_y_bound(X_val,region_a_ylow(y0,tmax,tcur),tcur,m);
    if(tcur>=tend,
      certmargin=stats[4]-ETA_NUM-spatial_radius-epsAB-epsC;
      minmargin=min(minmargin,certmargin);
      if(certmargin<=0,allok=0);
      write(filename,Str(Mfixed,",",tstart,",",tend,",",nodes-1,",",tcur,",",xleft,",",xright,",",stats[1],",",stats[2],",",stats[3],",",stats[4],",",stats[5],",",epsAB,",",epsC,",",spatial_radius,",",Dt0,",",0,",",0,",",certmargin));
      break;
    );
    /* eAB increases with t and eC decreases with t; use the opposite
       interval endpoints for those two bounds, as in Section 7. */
    derivs=derivative_bounds_rectangle(X_val,y0,tcur,tend,m,Mfixed);
    Dtfun=derivs[2];
    Dtpath=Dtfun+region_a_boundary_speed(y0,tmax,tcur)*derivs[1];
    available=stats[4]-ETA_NUM-spatial_radius-epsAB-epsC;
    if(available<=0 || Dtpath<=0,
      certmargin=available; allok=0;
      minmargin=min(minmargin,certmargin);
      write(filename,Str(Mfixed,",",tstart,",",tend,",",nodes-1,",",tcur,",",xleft,",",xright,",",stats[1],",",stats[2],",",stats[3],",",stats[4],",",stats[5],",",epsAB,",",epsC,",",spatial_radius,",",Dtfun,",",0,",",0,",",certmargin));
      print("  Nonpositive continuation margin at t = ",tcur);
      break;
    );
    dt=min(tend-tcur,0.8*available/Dtpath);
    /* The C-error bound uses the smallest lower y-bound and earliest t
       on the proposed interval. Shrink dt until its full-interval margin
       remains positive. */
    for(refine=1,60,
      tnext=min(tend,tcur+dt);
      path_speed=region_a_boundary_speed(y0,tmax,tnext);
      Dtpath=Dtfun+path_speed*derivs[1];
      epsC_interval=eC_uniform_y_bound(X_val,
        region_a_ylow(y0,tmax,tnext),tcur,m);
      eps_interval=epsAB+epsC_interval;
      available=stats[4]-ETA_NUM-spatial_radius-eps_interval;
      if(available-Dtpath*(tnext-tcur)>0,break);
      dt=dt/2;
    );
    if(dt<=10^(-30),error("Adaptive temporal step underflow in M-cell ",Mfixed));
    tnext=if(dt>=tend-tcur,tend,tcur+dt); dt=tnext-tcur;
    epsC=epsC_interval;
    certmargin=available-Dtpath*dt;
    minmargin=min(minmargin,certmargin);
    if(certmargin<=0,allok=0);
    write(filename,Str(Mfixed,",",tstart,",",tend,",",nodes-1,",",tcur,",",xleft,",",xright,",",stats[1],",",stats[2],",",stats[3],",",stats[4],",",stats[5],",",epsAB,",",epsC,",",spatial_radius,",",Dtfun,",",Dtpath,",",dt,",",certmargin));
    intervals+=1;
    if(intervals%25==0,
      print("  M = ",Mfixed,"; nodes = ",nodes,"; t = ",tcur,
            "; winding = ",stats[2],"; interval margin = ",certmargin));
    tcur=tnext;
  );
  write(summaryfile,Str(m,",",X_val,",",y0,",",tmax,",",Mfixed,",",tstart,",",tend,",",Dz,",",Dt0,",",Nseg,",",intervals,",",minmargin,",",windok,",",max_winding_res,",",max_arg_inc,",",directdiff,",",ETA_NUM));
  print("  M = ",Mfixed," done: intervals = ",intervals,
        "; minimum margin = ",minmargin,"; all windings zero = ",windok);
  return([allok,windok,minmargin,intervals,Nseg,directdiff,Mfixed,tstart,tend]);
}

/* Split the moving region-(a) set into all active fixed-M stripes.  This
   also handles the single-M case without a separate code path. */
compute_full_boundary_time(m,X_val,y0,tmax,target_spatial)={
  my(parity,Mlo,Mhi,Mfixed,outdir,filename,summaryfile,result,allok,windok,
     minmargin,total_intervals,max_direct,active_cells);
  parity=(1-kronecker(d,-1))/2;
  if(X_val<480 || D_CAP<=0 || D_CAP>1 || y0<=0 || y0>=D_CAP
      || tmax<=0 || tmax>=D_CAP^2/2 || y0^2+2*tmax>=D_CAP^2,
    error("Require X>=480, 0<t0<D_CAP^2/2, 0<y0<D_CAP, and y0^2+2*t0<D_CAP^2."));
  Mlo=ML(X_val,0,m); Mhi=ML(X_val+region_a_delta(y0),tmax,m);
  outdir=Str(CODE_OUTPUT_ROOT,"/gp_region_a_full_boundary_time");
  system(Str("mkdir -p '",outdir,"'"));
  filename=Str(outdir,"/boundary_time_m",m,"_d",d,".csv");
  summaryfile=Str(outdir,"/summary_boundary_time_m",m,"_d",d,".csv");
  system(Str("rm -f '",filename,"' '",summaryfile,"'"));
  write(filename,"M,cell_t_start,cell_t_end,j,t,xleft,xright,winding_real,winding_integer,winding_residual,min_abs_f,max_arg_increment,eAB_bound,eC_bound,spatial_radius,Dt_function_bound,Dt_path_bound,dt,certificate_margin");
  write(summaryfile,"m,X,y0,t0,M,cell_t_start,cell_t_end,Dz_global,Dt_at_cell_start,Nseg,number_of_time_intervals,min_certificate_margin,all_windings_zero,max_winding_residual,max_arg_increment,max_fast_direct_discrepancy,eta_num");
  print("Full region-(a) check for m = ",m,"; parity = ",parity,
        "; X = ",X_val,"; every M from ",Mlo," to ",Mhi," will be checked.");
  allok=1; windok=1; minmargin=1e100; total_intervals=0;
  max_direct=0; active_cells=0;
  for(Mfixed=Mlo,Mhi,
    result=compute_boundary_time_cell(m,X_val,y0,tmax,target_spatial,
      Mfixed,filename,summaryfile,parity);
    if(result[8]<result[9],
      active_cells+=1;
      if(result[1]==0,allok=0);
      if(result[2]==0,windok=0);
      minmargin=min(minmargin,result[3]);
      total_intervals+=result[4];
      max_direct=max(max_direct,result[6]);
    );
  );
  print("Active M-stripes checked = ",active_cells);
  print("Maximum fast/direct discrepancy at selected points = ",max_direct,
        " (diagnostic only; not the global ETA_NUM proof).");
  print("All sampled polygon windings are zero: ",windok);
  print("Minimum certificate margin over all M-stripes = ",minmargin);
  print("Total adaptive temporal intervals = ",total_intervals);
  print("Taylor evaluation allowance used = ",ETA_NUM,
        " (must be justified independently by the numerical section).");
  if(!allok || !windok,
    print("RESULT: NOT CERTIFIED; inspect the per-M CSV rows and revise the mesh/error bounds."),
    print("RESULT: every active M-stripe passed the sampled winding and margin checks, conditional on the global ETA_NUM bound and reliable argument evaluation."));
  print("Boundary/time data written to ",filename);
  print("Per-M summary written to ",summaryfile);
  return([allok,windok,minmargin,total_intervals,active_cells,max_direct]);
}

/* Optional visual diagnostic in the style of the Polymath error plots.
   PARI's lfunlambda supplies the completed Dirichlet L-function. The
   Gaussian integral below computes H_t^L, and the CSV compares |H_t/B_t-f_t|
   with the local e_A, e_B, e_{C,0} formulas. This quadrature is a numerical
   reference only; it is not an interval proof or a replacement for ETA_NUM. */
exact_heat_reference_L(x,y,t,L)={
  my(s0=sminusL(x,y));
  /* PARI normalizes the completed Dirichlet L-function with a factor 1/2;
     the manuscript uses xi_L(s)=(m/pi)^((s+a)/2) Gamma((s+a)/2)L(s).
     Restore that factor in both the t=0 value and its heat evolution. */
  if(t==0,return(2*lfunlambda(L,s0)));
  return(2*intnum(v=-12,12,
    lfunlambda(L,s0+sqrt(t)*v)*exp(-v^2))/sqrt(Pi));
}

compute_error_scan(m,X_val,y_val,tval,number_of_points)= {
  my(parity,L_exact,outdir,filename,j,x,M,fval,Hval,Bval,residual,bounds,
     eA,eB,eC,total);
  if(number_of_points<3,error("Use at least three residual samples."));
  parity=(1-kronecker(d,-1))/2;
  /* High imaginary parts: request PARI's Riemann--Siegel evaluation path. */
  L_exact=lfuninit(lfuncreate(d),[]);
  outdir=Str(CODE_OUTPUT_ROOT,"/gp_region_a_full_boundary_time");
  system(Str("mkdir -p '",outdir,"'"));
  filename=Str(outdir,"/error_scan_m",m,"_d",d,".csv");
  system(Str("rm -f '",filename,"'"));
  write(filename,"x,log10x,M,residual_H_over_B_minus_f,e_A,e_B,e_C0,e_total");
  print("Computing direct heat-integral residuals at ",number_of_points,
        " logarithmically spaced points from X to 10X.");
  for(j=0,number_of_points-1,
    x=X_val*10^(j/(number_of_points-1));
    M=ML(x,tval,m);
    fval=abbeff_direct(x,y_val,tval,m,parity,chi_m);
    Hval=exact_heat_reference_L(x,y_val,tval,L_exact);
    Bval=MtL(splusL(x,y_val),tval,m,parity);
    residual=abs(Hval/Bval-fval);
    bounds=error_bounds_new(x,y_val,tval,m);
    eA=bounds[1]; eB=bounds[2]; eC=bounds[3]; total=eA+eB+eC;
    write(filename,Str(x,",",log(x)/log(10),",",M,",",residual,",",
      eA,",",eB,",",eC,",",total));
    if(residual>total,
      print("WARNING: sampled residual exceeds e_A+e_B+e_C0 at x = ",x,
            "; check the quadrature and error formulas."));
    if(j%5==0,print("  residual sample ",j+1,"/",number_of_points,
                    "; x = ",x,"; residual = ",residual));
  );
  print("Error diagnostic written to ",filename);
  print("The heat-integral residual scan is a floating-point diagnostic, not a certificate.");
  return(filename);
}

/* Optional data export for the two finite-x Riemann--Siegel comparison plots.
   These CSVs use the selected conductor and discriminant; no values are digitized from the old
   raster figures.  The heat-integral column is a floating-point diagnostic. */
write_riemann_siegel_comparison_data(filename,yval,tval,xmin,xmax,step,m,parity,L_exact)={
  my(x,fval,Hval,Bval);
  system(Str("rm -f '",filename,"'"));
  write(filename,"x,ft_abs,Ht_over_Bt_abs");
  forstep(x=xmin,xmax,step,
    fval=abbeff_direct(x,yval,tval,m,parity,chi_m);
    Hval=exact_heat_reference_L(x,yval,tval,L_exact);
    Bval=MtL(splusL(x,yval),tval,m,parity);
    write(filename,Str(x,",",abs(fval),",",abs(Hval/Bval)));
  );
  return(filename);
}

compute_riemann_siegel_comparisons(m)={
  my(parity,L_exact,outdir,fig,yval,tval,range,xmin,xmax,filename,files,range_name);
  parity=(1-kronecker(d,-1))/2;
  L_exact=lfuninit(lfuncreate(d),[]);
  outdir=Str(CODE_OUTPUT_ROOT,"/riemann_siegel_comparison_m",m,"_d",d);
  system(Str("mkdir -p '",outdir,"'"));
  files=[];
  for(fig=5,6,
    yval=if(fig==5,0.9,0.0);
    tval=if(fig==5,0.1,0.3);
    for(range=1,2,
      xmin=if(range==1,1000,1000000);
      xmax=if(range==1,1030,1000030);
      range_name=if(range==1,"small","large");
      filename=Str(outdir,"/figure",fig,"_m",m,"_d",d,"_",range_name,".csv");
      write_riemann_siegel_comparison_data(
        filename,yval,tval,xmin,xmax,0.5,m,parity,L_exact);
      files=concat(files,[filename]);
      print("Riemann--Siegel comparison data written: ",filename,
            " (y=",yval,", t=",tval,")");
    );
  );
  print("These direct heat-integral samples are plotting diagnostics, not a proof certificate.");
  return(files);
}

/* Run switches. The region-(a) routine automatically splits the moving
   zero-free set into fixed-M stripes, including the case where M varies. Set RUN_ERROR_SCAN=1
   only for the slower direct heat-integral diagnostic. */
RUN_LEFT_EDGE_CHECK = 0;
RUN_FULL_BOUNDARY_TIME_CHECK = 0;
RUN_ERROR_SCAN = 0;
RUN_RIEMANN_SIEGEL_COMPARISONS = 0;
ERROR_SCAN_POINTS = 21;

run_selected_checks()={
  my(left_edge_result,full_boundary_time_result,error_scan_result,rs_comparison_result);
  if(RUN_LEFT_EDGE_CHECK,
    left_edge_result=compute_left_edge(m,X,y0,t0,TARGET_INTERP),
    print("Skipping the left-edge check."));
  if(RUN_FULL_BOUNDARY_TIME_CHECK,
    full_boundary_time_result=compute_full_boundary_time(m,X,y0,t0,0.35),
    print("Skipping the full boundary/time check."));
  /* Set RUN_ERROR_SCAN to 1 to run the slower direct heat-integral diagnostic. */
  if(RUN_ERROR_SCAN,
    error_scan_result=compute_error_scan(m,X,y0,t0,ERROR_SCAN_POINTS),
    print("Skipping the optional heat-integral residual scan."));
  if(RUN_RIEMANN_SIEGEL_COMPARISONS,
    rs_comparison_result=compute_riemann_siegel_comparisons(m),
    print("Skipping the optional Figure 5/6 comparison-data export."));
};
run_selected_checks();

print("AB_GP_UNIFORM_4=",eAB_uniform_bound(49999509.074627399444580,13/100,5031/20000,4));
print("AB_GP_STRIPE_4=",eAB_cell_bound(49999509.074627399444580,13/100,(5031/20000)/2,5031/20000,4,3989));

print("AB_GP_UNIFORM_7=",eAB_uniform_bound(28570747.258932396769524,3/20,6743/25000,7));
print("AB_GP_STRIPE_7=",eAB_cell_bound(28570747.258932396769524,3/20,(6743/25000)/2,6743/25000,7,3989));
