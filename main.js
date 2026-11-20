(() => {
  'use strict';
  // Keep links to sections of the previous single-page homepage useful.
  const path = window.location.pathname;
  if (path !== '/' && path !== '/index.html' && path !== '/zh/' && path !== '/zh/index.html') return;
  const prefix = path.startsWith('/zh/') ? '/zh' : '';
  const destinations = {
    '#papers': '/research/#papers',
    '#research': '/research/#interests',
    '#talks': '/talks/',
    '#about': '/about/',
    '#resources': '/about/#resources'
  };
  const destination = destinations[window.location.hash];
  if (destination) window.location.replace(prefix + destination);
})();
